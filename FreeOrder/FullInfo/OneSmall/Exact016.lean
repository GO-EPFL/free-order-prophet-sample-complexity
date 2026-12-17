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
def q81xInput : Cubes := tailSetInput.drop 40
theorem q81xDone : Solved pMiddleOne .small 81 1 q81xInput :=
  (tailSetDone.slice (a:=40) (m:=1) (by decide +kernel)).of_first
def q82xInput : Cubes := tailSetInput.drop 41
theorem q82xDone : Solved pMiddleOne .small 82 1 q82xInput :=
  (tailSetDone.slice (a:=41) (m:=1) (by decide +kernel)).of_first
def q83xInput : Cubes := tailSetInput.drop 42
theorem q83xDone : Solved pMiddleOne .small 84 1 q83xInput :=
  (tailSetDone.slice (a:=42) (m:=1) (by decide +kernel)).of_first
def q84xInput : Cubes := tailSetInput.drop 43
theorem q84xDone : Solved pMiddleOne .small 81 1 q84xInput :=
  (tailSetDone.slice (a:=43) (m:=1) (by decide +kernel)).of_first
end FreeOrder.FullInfo.Packed.GenOneSmall
