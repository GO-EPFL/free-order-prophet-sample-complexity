import FreeOrder.Certificate.PanelData
import FreeOrder.Certificate.PanelBridge
open Cert Cert.Large

namespace FreeOrder.FullInfo
/-! A single potential on the overlapping weight intervals from 0.20 to 0.48. -/
def pWide : Panel :=
⟨200,480,1280451559424,344547211520,-132051990528,-667498337280,-43860213760,1679015669760,-3713585479680,4219030945792,0,8333713408,8352178176,81264566272,
(.arm .x (.arm .y (.arm .h (.arm .l (.num (-114550588416)) (.num (-80571006976))) (.num (127664398336))) (.arm .y (.num (-91039268864)) (.num (83562881024)))) (.num (-4793737216))),
(.arm .x (.arm .y (.num (136767369216)) (.num (84515676160))) (.arm .y (.num (-331308228608)) (.num (210006720512))))⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
theorem wide_valid : pWide.valid = true := by decide +kernel
theorem wide_xy : xy pWide.a = true := by decide +kernel

end FreeOrder.FullInfo
