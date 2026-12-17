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
def q85xInput : Cubes := tailSetInput.drop 44
theorem q85xDone : Solved pMiddleOne .small 81 1 q85xInput :=
  (tailSetDone.slice (a:=44) (m:=1) (by decide +kernel)).of_first
def q86xInput : Cubes := tailSetInput.drop 45
theorem q86xDone : Solved pMiddleOne .small 81 1 q86xInput :=
  (tailSetDone.slice (a:=45) (m:=1) (by decide +kernel)).of_first
def q87xInput : Cubes := tailSetInput.drop 46
theorem q87xDone : Solved pMiddleOne .small 81 1 q87xInput :=
  (tailSetDone.slice (a:=46) (m:=1) (by decide +kernel)).of_first
def q88xInput : Cubes := tailSetInput.drop 47
theorem q88xDone : Solved pMiddleOne .small 82 1 q88xInput :=
  (tailSetDone.slice (a:=47) (m:=1) (by decide +kernel)).of_first
end FreeOrder.FullInfo.Packed.GenOneSmall
