import FreeOrder.FullInfo.MiddleOne
import FreeOrder.Certificate.PanelBridge
open Cert Cert.Large
namespace FreeOrder.FullInfo

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
theorem middleOne_valid : pMiddleOne.valid = true := by decide +kernel
theorem middleOne_xy : xy pMiddleOne.a = true := by decide +kernel

end FreeOrder.FullInfo
