// SkateItMod v2
// Simulates a complete phone toss (pop -> free-fall with spin/flip -> catch jolt -> rest)
// by feeding consistent fake data to the CoreMotion calls Skate-It! actually uses:
//   CMDeviceMotion: rotationRate, userAcceleration, gravity, attitude(quaternion)
#import <UIKit/UIKit.h>
#import <CoreMotion/CoreMotion.h>
#import <QuartzCore/QuartzCore.h>
#import <objc/runtime.h>
#import <string.h>
#import <math.h>

#pragma mark - tiny 3D math
typedef struct { double m[3][3]; } M3;
typedef struct { double x, y, z; } V3;
static M3 M3Id(void) { M3 r = {{{1,0,0},{0,1,0},{0,0,1}}}; return r; }
static M3 M3Mul(M3 a, M3 b) { M3 r; for (int i=0;i<3;i++) for (int j=0;j<3;j++) { r.m[i][j]=0; for (int k=0;k<3;k++) r.m[i][j]+=a.m[i][k]*b.m[k][j]; } return r; }
static M3 M3T(M3 a) { M3 r; for (int i=0;i<3;i++) for (int j=0;j<3;j++) r.m[i][j]=a.m[j][i]; return r; }
static V3 M3V(M3 a, V3 v) { V3 r = { a.m[0][0]*v.x+a.m[0][1]*v.y+a.m[0][2]*v.z, a.m[1][0]*v.x+a.m[1][1]*v.y+a.m[1][2]*v.z, a.m[2][0]*v.x+a.m[2][1]*v.y+a.m[2][2]*v.z }; return r; }
static M3 RotX(double a) { double c=cos(a), s=sin(a); M3 r = {{{1,0,0},{0,c,-s},{0,s,c}}}; return r; }
static M3 RotY(double a) { double c=cos(a), s=sin(a); M3 r = {{{c,0,s},{0,1,0},{-s,0,c}}}; return r; }
static M3 RotZ(double a) { double c=cos(a), s=sin(a); M3 r = {{{c,-s,0},{s,c,0},{0,0,1}}}; return r; }

static M3 M3FromQ(CMQuaternion q) {
  double x=q.x,y=q.y,z=q.z,w=q.w, n=sqrt(x*x+y*y+z*z+w*w);
  if (n < 1e-9) return M3Id();
  x/=n; y/=n; z/=n; w/=n;
  M3 r = {{{1-2*(y*y+z*z), 2*(x*y-z*w),   2*(x*z+y*w)},
           {2*(x*y+z*w),   1-2*(x*x+z*z), 2*(y*z-x*w)},
           {2*(x*z-y*w),   2*(y*z+x*w),   1-2*(x*x+y*y)}}};
  return r;
}
static CMQuaternion QFromM3(M3 R) {
  CMQuaternion q; double t = R.m[0][0]+R.m[1][1]+R.m[2][2];
  if (t > 0) { double s = sqrt(t+1.0)*2; q.w=0.25*s; q.x=(R.m[2][1]-R.m[1][2])/s; q.y=(R.m[0][2]-R.m[2][0])/s; q.z=(R.m[1][0]-R.m[0][1])/s; }
  else if (R.m[0][0]>R.m[1][1] && R.m[0][0]>R.m[2][2]) { double s = sqrt(1.0+R.m[0][0]-R.m[1][1]-R.m[2][2])*2; q.w=(R.m[2][1]-R.m[1][2])/s; q.x=0.25*s; q.y=(R.m[0][1]+R.m[1][0])/s; q.z=(R.m[0][2]+R.m[2][0])/s; }
  else if (R.m[1][1]>R.m[2][2]) { double s = sqrt(1.0+R.m[1][1]-R.m[0][0]-R.m[2][2])*2; q.w=(R.m[0][2]-R.m[2][0])/s; q.x=(R.m[0][1]+R.m[1][0])/s; q.y=0.25*s; q.z=(R.m[1][2]+R.m[2][1])/s; }
  else { double s = sqrt(1.0+R.m[2][2]-R.m[0][0]-R.m[1][1])*2; q.w=(R.m[1][0]-R.m[0][1])/s; q.x=(R.m[0][2]+R.m[2][0])/s; q.y=(R.m[1][2]+R.m[2][1])/s; q.z=0.25*s; }
  return q;
}

#pragma mark - toss simulation
// Axes: x = pitch, y = flip axis (long axis of the phone/board), z = vertical spin.
static const double kPop = 0.10, kCatch = 0.09, kRest = 0.30;
static int    gFlips = 1;        // -5..5  (+ kickflip, - heelflip)
static int    gSpinHalf = 0;     // half-turns: 2 = 360deg, 6 = 1080deg
static BOOL   gLate = NO;        // flip only in the second half of the flight
static int    gPitch = 0;        // -3..3 pitch turns (impossible-style, rotation about the lateral axis)
static BOOL   gMirror = NO;      // swaps spin direction (regular/goofy)
static BOOL   gFlipMirror = NO;  // swaps kickflip/heelflip direction
static BOOL   gPitchMirror = NO; // swaps impossible direction
static double gMaxRate = 35.0;   // rad/s cap used to stretch air time for big tricks
static double gAirScale = 1.0;   // multiplies base air time

static BOOL   gRunning = NO;
static double gT0 = 0, gAir = 0, gPeak = 0;
static int    gRunFlips = 0, gRunSpinHalf = 0, gRunPitch = 0; static BOOL gRunLate = NO;
static M3     gR0; static BOOL gHaveBase = NO;
static int    gReads[10];
enum { R_DMROT, R_DMUSER, R_DMGRAV, R_QUAT, R_MAT, R_EULER, R_GYRO, R_ACC, R_COUNT };

typedef struct { BOOL on; M3 R; V3 w; V3 user; V3 grav; } Frame;

static void StartTrick(void) {
  gRunFlips = gFlipMirror ? -gFlips : gFlips; gRunSpinHalf = gMirror ? -gSpinHalf : gSpinHalf; gRunPitch = gPitchMirror ? -gPitch : gPitch; gRunLate = gLate;
  double flipWin = gRunLate ? 0.45 : 0.90, spinWin = 0.90;
  double air = 0.60 * gAirScale;
  double needFlip = fabs((double)gRunFlips) * 2*M_PI / (gMaxRate * flipWin);
  double needSpin = fabs((double)gRunSpinHalf) * M_PI / (gMaxRate * spinWin);
  double needPitch = fabs((double)gRunPitch) * 2*M_PI / (gMaxRate * flipWin);
  air = fmax(air, fmax(needFlip, fmax(needSpin, needPitch)));
  gAir = air;
  gPeak = fmax(fmax(fabs((double)gRunFlips), fabs((double)gRunPitch))*2*M_PI/(flipWin*air), fabs((double)gRunSpinHalf)*M_PI/(spinWin*air));
  if (!gHaveBase) gR0 = M3Id();
  gT0 = CACurrentMediaTime();
  gRunning = YES;
}

static Frame Sample(void) {
  Frame f; memset(&f, 0, sizeof f);
  if (!gRunning) return f;
  double t = CACurrentMediaTime() - gT0;
  double total = kPop + gAir + kCatch + kRest;
  if (t >= total) { gRunning = NO; return f; }
  f.on = YES;
  double flipTurns = gRunFlips, spinTurns = gRunSpinHalf / 2.0, pitchTurns = gRunPitch;
  double flipA = gRunLate ? 0.50 : 0.05, flipB = 0.95, spinA = 0.05, spinB = 0.95;
  double th = 0, ph = 0, ps = 0, thd = 0, phd = 0, psd = 0, userZ = 0;
  double u = (t - kPop) / gAir; // flight progress
  if (t < kPop) { userZ = -(gAir / (2*kPop)); u = 0; }              // push up (user accel is -kinematic)
  else if (t < kPop + gAir) { userZ = 1.0; }                        // free fall: raw accel = 0
  else if (t < kPop + gAir + kCatch) { userZ = -(gAir / (2*kCatch)); u = 1; } // catch jolt
  else { u = 1; }
  double cu = fmin(fmax(u, 0), 1);
  double fp = fmin(fmax((cu - flipA)/(flipB - flipA), 0), 1);
  double sp = fmin(fmax((cu - spinA)/(spinB - spinA), 0), 1);
  ph = flipTurns * 2*M_PI * fp;  th = spinTurns * 2*M_PI * sp;  ps = pitchTurns * 2*M_PI * fp;
  if (u > 0 && u < 1) {
    if (cu > flipA && cu < flipB) { phd = flipTurns * 2*M_PI / ((flipB-flipA)*gAir); psd = pitchTurns * 2*M_PI / ((flipB-flipA)*gAir); }
    if (cu > spinA && cu < spinB) thd = spinTurns * 2*M_PI / ((spinB-spinA)*gAir);
  }
  M3 Rxy = M3Mul(RotY(ph), RotX(ps));
  M3 R = M3Mul(M3Mul(RotZ(th), gR0), Rxy);
  M3 Rt = M3T(R);
  V3 w1 = M3V(Rt, (V3){0,0,thd});          // world-vertical spin seen in device frame
  V3 w2a = M3V(RotX(-ps), (V3){0, phd, 0});  // flip about the device's own long axis
  V3 w2 = {w2a.x + psd, w2a.y, w2a.z};       // + pitch rotation about the lateral axis
  f.R = R; f.w = (V3){w1.x+w2.x, w1.y+w2.y, w1.z+w2.z};
  f.user = M3V(Rt, (V3){0,0,userZ});
  f.grav = M3V(Rt, (V3){0,0,-1});
  return f;
}

#pragma mark - hooks
static void Hook(Class c, SEL s, id block) {
  Method m = class_getInstanceMethod(c, s);
  if (m) method_setImplementation(m, imp_implementationWithBlock(block));
}
#define ORIG(c, s, T) T (*orig)(id, SEL) = (T (*)(id, SEL))method_getImplementation(class_getInstanceMethod(c, s))

static void InstallHooks(void) {
  Class DM = CMDeviceMotion.class, AT = CMAttitude.class, GY = CMGyroData.class, AC = CMAccelerometerData.class;
  if (class_getInstanceMethod(DM, @selector(rotationRate))) {
    ORIG(DM, @selector(rotationRate), CMRotationRate);
    Hook(DM, @selector(rotationRate), ^CMRotationRate(id s) { gReads[R_DMROT]++; Frame f = Sample();
      if (f.on) { CMRotationRate r = {f.w.x, f.w.y, f.w.z}; return r; } return orig(s, @selector(rotationRate)); });
  }
  if (class_getInstanceMethod(DM, @selector(userAcceleration))) {
    ORIG(DM, @selector(userAcceleration), CMAcceleration);
    Hook(DM, @selector(userAcceleration), ^CMAcceleration(id s) { gReads[R_DMUSER]++; Frame f = Sample();
      if (f.on) { CMAcceleration a = {f.user.x, f.user.y, f.user.z}; return a; } return orig(s, @selector(userAcceleration)); });
  }
  if (class_getInstanceMethod(DM, @selector(gravity))) {
    ORIG(DM, @selector(gravity), CMAcceleration);
    Hook(DM, @selector(gravity), ^CMAcceleration(id s) { gReads[R_DMGRAV]++; Frame f = Sample();
      if (f.on) { CMAcceleration a = {f.grav.x, f.grav.y, f.grav.z}; return a; } return orig(s, @selector(gravity)); });
  }
  if (class_getInstanceMethod(AT, @selector(quaternion))) {
    ORIG(AT, @selector(quaternion), CMQuaternion);
    Hook(AT, @selector(quaternion), ^CMQuaternion(id s) { gReads[R_QUAT]++; Frame f = Sample();
      if (f.on) return QFromM3(f.R);
      CMQuaternion q = orig(s, @selector(quaternion)); gR0 = M3FromQ(q); gHaveBase = YES; return q; });
  }
  if (class_getInstanceMethod(AT, @selector(rotationMatrix))) {
    ORIG(AT, @selector(rotationMatrix), CMRotationMatrix);
    Hook(AT, @selector(rotationMatrix), ^CMRotationMatrix(id s) { gReads[R_MAT]++; Frame f = Sample();
      if (f.on) { CMRotationMatrix r = {f.R.m[0][0],f.R.m[0][1],f.R.m[0][2],f.R.m[1][0],f.R.m[1][1],f.R.m[1][2],f.R.m[2][0],f.R.m[2][1],f.R.m[2][2]}; return r; }
      return orig(s, @selector(rotationMatrix)); });
  }
  SEL eul[3] = { @selector(roll), @selector(pitch), @selector(yaw) };   // count only (diagnostics)
  for (int i = 0; i < 3; i++) {
    SEL sel = eul[i]; Method m = class_getInstanceMethod(AT, sel); if (!m) continue;
    double (*o)(id, SEL) = (double (*)(id, SEL))method_getImplementation(m);
    method_setImplementation(m, imp_implementationWithBlock(^double(id s) { gReads[R_EULER]++; return o(s, sel); }));
  }
  if (class_getInstanceMethod(GY, @selector(rotationRate))) {
    ORIG(GY, @selector(rotationRate), CMRotationRate);
    Hook(GY, @selector(rotationRate), ^CMRotationRate(id s) { gReads[R_GYRO]++; Frame f = Sample();
      if (f.on) { CMRotationRate r = {f.w.x, f.w.y, f.w.z}; return r; } return orig(s, @selector(rotationRate)); });
  }
  if (class_getInstanceMethod(AC, @selector(acceleration))) {
    ORIG(AC, @selector(acceleration), CMAcceleration);
    Hook(AC, @selector(acceleration), ^CMAcceleration(id s) { gReads[R_ACC]++; Frame f = Sample();
      if (f.on) { CMAcceleration a = {f.grav.x+f.user.x, f.grav.y+f.user.y, f.grav.z+f.user.z}; return a; }
      return orig(s, @selector(acceleration)); });
  }
}

#pragma mark - menu
typedef struct { const char *n; int cat; int f; int s; int p; BOOL l; } TrickDef; // flips, spin half-turns, pitch turns, late
static const TrickDef kTricks[] = {
  {"Kickflip",0,1,0,0,0}, {"Heelflip",0,-1,0,0,0}, {"Double Kickflip",0,2,0,0,0}, {"Double Heelflip",0,-2,0,0,0},
  {"Triple Kickflip",0,3,0,0,0}, {"4x Kickflip",0,4,0,0,0}, {"5x Kickflip",0,5,0,0,0}, {"5x Heelflip",0,-5,0,0,0},
  {"Shuvit",1,0,1,0,0}, {"FS Shuvit",1,0,-1,0,0}, {"Varial Kickflip",1,1,1,0,0}, {"Hardflip",1,1,-1,0,0},
  {"Varial Heelflip",1,-1,-1,0,0}, {"Inward Heelflip",1,-1,1,0,0}, {"Double Varial Kickflip",1,2,1,0,0}, {"Double Varial Heelflip",1,-2,-1,0,0},
  {"Impossible",2,0,0,1,0}, {"Impossible (other way)",2,0,0,-1,0}, {"Impossible + Shuvit",2,0,1,1,0},
  {"Impossible + FS Shuvit",2,0,-1,1,0}, {"Impossible + 360",2,0,2,1,0}, {"Double Impossible",2,0,0,2,0},
  {"360 Flip",3,1,2,0,0}, {"Laser Flip",3,-1,-2,0,0}, {"360 Shuvit",3,0,2,0,0}, {"360 FS Shuvit",3,0,-2,0,0},
  {"540 Shuvit",3,0,3,0,0}, {"720 Shuvit",3,0,4,0,0}, {"720 Flip",3,1,4,0,0}, {"1080 Shuvit",3,0,6,0,0}, {"1080 + 5x Flip",3,5,6,0,0},
  {"Late Kickflip",4,1,0,0,1}, {"Late Heelflip",4,-1,0,0,1}, {"Late Double Kickflip",4,2,0,0,1},
  {"360 Late Flip",4,1,2,0,1}, {"Late 5x Flip",4,5,0,0,1},
};
static const int kTrickCount = sizeof(kTricks)/sizeof(kTricks[0]);
static NSString *const kCats[] = {@"Flips", @"Shuvits & Varials", @"Impossibles", @"360s & Big Spins", @"Late Flips"};
static NSString *gLastName = @"(none yet)";

@interface SIMMenu : NSObject
+ (void)install;
@end

static UIWindow *FrontWindow(void) {
  for (UIScene *s in UIApplication.sharedApplication.connectedScenes) {
    if (![s isKindOfClass:UIWindowScene.class]) continue;
    for (UIWindow *w in ((UIWindowScene *)s).windows) if (w.isKeyWindow) return w;
    UIWindow *f = ((UIWindowScene *)s).windows.firstObject; if (f) return f;
  }
  return nil;
}

@implementation SIMMenu
+ (void)install {
  dispatch_after(dispatch_time(DISPATCH_TIME_NOW, 3 * NSEC_PER_SEC), dispatch_get_main_queue(), ^{
    UIWindow *w = FrontWindow();
    if (!w) { [self install]; return; }
    UIButton *b = [UIButton buttonWithType:UIButtonTypeSystem];
    b.frame = CGRectMake(16, 90, 84, 34);
    b.backgroundColor = [UIColor colorWithWhite:0 alpha:0.75];
    [b setTitle:@"MOD" forState:UIControlStateNormal];
    [b setTitleColor:UIColor.greenColor forState:UIControlStateNormal];
    b.layer.cornerRadius = 9; b.layer.borderWidth = 1; b.layer.borderColor = UIColor.greenColor.CGColor;
    [b addTarget:self action:@selector(openMenu:) forControlEvents:UIControlEventTouchUpInside];
    [b addGestureRecognizer:[[UIPanGestureRecognizer alloc] initWithTarget:self action:@selector(drag:)]];
    [w addSubview:b];
  });
}
+ (void)drag:(UIPanGestureRecognizer *)g {
  UIView *v = g.view; CGPoint t = [g translationInView:v.superview];
  v.center = CGPointMake(v.center.x + t.x, v.center.y + t.y); [g setTranslation:CGPointZero inView:v.superview];
}
+ (void)show:(UIAlertController *)a from:(UIView *)src {
  UIViewController *vc = FrontWindow().rootViewController; while (vc.presentedViewController) vc = vc.presentedViewController;
  a.popoverPresentationController.sourceView = src; a.popoverPresentationController.sourceRect = src.bounds;
  [vc presentViewController:a animated:YES completion:nil];
}
+ (void)reopen:(UIView *)src { dispatch_async(dispatch_get_main_queue(), ^{ [self openMenu:(UIButton *)src]; }); }

// MAIN MENU: pick a category, then a trick. One tap on a trick fires it.
+ (void)openMenu:(UIButton *)src {
  UIAlertController *a = [UIAlertController alertControllerWithTitle:@"Pick a trick"
    message:[NSString stringWithFormat:@"Hold the phone flat, screen up, and keep it still.\nLast trick: %@", gLastName]
    preferredStyle:UIAlertControllerStyleActionSheet];
  for (int c = 0; c < 5; c++) {
    [a addAction:[UIAlertAction actionWithTitle:kCats[c] style:UIAlertActionStyleDefault handler:^(UIAlertAction *x) { [self category:c from:src]; }]];
  }
  [a addAction:[UIAlertAction actionWithTitle:@"Settings / Fix wrong direction" style:UIAlertActionStyleDefault handler:^(UIAlertAction *x) { [self settings:src]; }]];
  [a addAction:[UIAlertAction actionWithTitle:@"Close" style:UIAlertActionStyleCancel handler:nil]];
  [self show:a from:src];
}

+ (void)category:(int)c from:(UIView *)src {
  UIAlertController *a = [UIAlertController alertControllerWithTitle:kCats[c] message:@"Tap a trick. It starts in about 1 second." preferredStyle:UIAlertControllerStyleActionSheet];
  for (int i = 0; i < kTrickCount; i++) {
    if (kTricks[i].cat != c) continue;
    const TrickDef *t = &kTricks[i];
    [a addAction:[UIAlertAction actionWithTitle:@(t->n) style:UIAlertActionStyleDefault handler:^(UIAlertAction *x) {
      gFlips = t->f; gSpinHalf = t->s; gPitch = t->p; gLate = t->l; gLastName = @(t->n);
      dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(1.0 * NSEC_PER_SEC)), dispatch_get_main_queue(), ^{ StartTrick(); });
    }]];
  }
  [a addAction:[UIAlertAction actionWithTitle:@"Back" style:UIAlertActionStyleCancel handler:^(UIAlertAction *x) { [self reopen:src]; }]];
  [self show:a from:src];
}

+ (void)settings:(UIView *)src {
  NSString *msg = [NSString stringWithFormat:
    @"Game shows the WRONG trick name?\n• Hardflip came out as Varial Kickflip (or shuvits are reversed) → swap spin\n• Kickflip came out as Heelflip → swap flip\n• Impossible goes the wrong way → swap pitch\n\nSensor reads: rot %d user %d grav %d quat %d | last air %.2fs peak %.1f rad/s",
    gReads[R_DMROT], gReads[R_DMUSER], gReads[R_DMGRAV], gReads[R_QUAT], gAir, gPeak];
  UIAlertController *a = [UIAlertController alertControllerWithTitle:@"Settings" message:msg preferredStyle:UIAlertControllerStyleActionSheet];
  [a addAction:[UIAlertAction actionWithTitle:[NSString stringWithFormat:@"Swap spin direction: %@", gMirror ? @"ON" : @"OFF"] style:UIAlertActionStyleDefault handler:^(UIAlertAction *x) { gMirror = !gMirror; [self settings:src]; }]];
  [a addAction:[UIAlertAction actionWithTitle:[NSString stringWithFormat:@"Swap flip direction: %@", gFlipMirror ? @"ON" : @"OFF"] style:UIAlertActionStyleDefault handler:^(UIAlertAction *x) { gFlipMirror = !gFlipMirror; [self settings:src]; }]];
  [a addAction:[UIAlertAction actionWithTitle:[NSString stringWithFormat:@"Swap pitch direction: %@", gPitchMirror ? @"ON" : @"OFF"] style:UIAlertActionStyleDefault handler:^(UIAlertAction *x) { gPitchMirror = !gPitchMirror; [self settings:src]; }]];
  [a addAction:[UIAlertAction actionWithTitle:[NSString stringWithFormat:@"Air time: x%.2f (tap to change)", gAirScale] style:UIAlertActionStyleDefault handler:^(UIAlertAction *x) {
    double o[] = {0.8,1.0,1.25,1.5,2.0}; int n = 0; for (int i=0;i<5;i++) if (fabs(o[i]-gAirScale)<0.01) n = (i+1)%5; gAirScale = o[n]; [self settings:src]; }]];
  [a addAction:[UIAlertAction actionWithTitle:[NSString stringWithFormat:@"Max spin rate: %.0f rad/s (tap to change)", gMaxRate] style:UIAlertActionStyleDefault handler:^(UIAlertAction *x) {
    double o[] = {20,28,35,45}; int n = 0; for (int i=0;i<4;i++) if (fabs(o[i]-gMaxRate)<0.01) n = (i+1)%4; gMaxRate = o[n]; [self settings:src]; }]];
  [a addAction:[UIAlertAction actionWithTitle:@"Back" style:UIAlertActionStyleCancel handler:^(UIAlertAction *x) { [self reopen:src]; }]];
  [self show:a from:src];
}
@end

__attribute__((constructor)) static void SkateItModInit(void) {
  gR0 = M3Id();
  InstallHooks();
  [SIMMenu install];
}
