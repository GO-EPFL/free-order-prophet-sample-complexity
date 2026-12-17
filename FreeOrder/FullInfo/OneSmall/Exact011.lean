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
def q61xInput : Cubes := tailSetInput.drop 20
theorem q61xDone : Solved pMiddleOne .small 81 1 q61xInput :=
  (tailSetDone.slice (a:=20) (m:=1) (by decide +kernel)).of_first
def q62xInput : Cubes := tailSetInput.drop 21
theorem q62xDone : Solved pMiddleOne .small 81 1 q62xInput :=
  (tailSetDone.slice (a:=21) (m:=1) (by decide +kernel)).of_first
def q63xInput : Cubes := tailSetInput.drop 22
theorem q63xDone : Solved pMiddleOne .small 81 1 q63xInput :=
  (tailSetDone.slice (a:=22) (m:=1) (by decide +kernel)).of_first
def q64xInput : Cubes := tailSetInput.drop 23
theorem q64xDone : Solved pMiddleOne .small 82 1 q64xInput :=
  (tailSetDone.slice (a:=23) (m:=1) (by decide +kernel)).of_first
end FreeOrder.FullInfo.Packed.GenOneSmall
