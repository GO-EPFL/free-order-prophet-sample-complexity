import FreeOrder.FullInfo.MidSixPanel
import FreeOrder.Certificate.PanelBridge

open Cert Cert.Large
namespace FreeOrder.FullInfo

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

theorem midSix_valid : pMidSix.valid = true := by decide +kernel
theorem midSix_xy : xy pMidSix.a = true := by decide +kernel

end FreeOrder.FullInfo
