import FreeOrder.FullInfo.BatchLinks
import FreeOrder.FullInfo.OneSmall.Exact006
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.FullInfo.ExactPayment
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOneSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q57xInput : Cubes := tailSetInput.drop 16
theorem q57xDone : Solved pMiddleOne .small 81 1 q57xInput :=
  (tailSetDone.slice (a:=16) (m:=1) (by decide +kernel)).of_first
def q58xInput : Cubes := tailSetInput.drop 17
theorem q58xDone : Solved pMiddleOne .small 82 1 q58xInput :=
  (tailSetDone.slice (a:=17) (m:=1) (by decide +kernel)).of_first
def q59xInput : Cubes := tailSetInput.drop 18
theorem q59xDone : Solved pMiddleOne .small 84 1 q59xInput :=
  (tailSetDone.slice (a:=18) (m:=1) (by decide +kernel)).of_first
def q60xInput : Cubes := tailSetInput.drop 19
theorem q60xDone : Solved pMiddleOne .small 81 1 q60xInput :=
  (tailSetDone.slice (a:=19) (m:=1) (by decide +kernel)).of_first
end FreeOrder.FullInfo.Packed.GenOneSmall
