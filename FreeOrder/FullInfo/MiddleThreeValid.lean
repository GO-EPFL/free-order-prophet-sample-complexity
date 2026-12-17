import FreeOrder.FullInfo.MiddleThree
import FreeOrder.Certificate.PanelBridge
open Cert Cert.Large
namespace FreeOrder.FullInfo

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
theorem middleThree_valid : pMiddleThree.valid = true := by decide +kernel
theorem middleThree_xy : xy pMiddleThree.a = true := by decide +kernel

end FreeOrder.FullInfo
