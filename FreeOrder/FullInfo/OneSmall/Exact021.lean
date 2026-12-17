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
def q101xInput : Cubes := tailSetInput.drop 60
theorem q101xDone : Solved pMiddleOne .small 84 1 q101xInput :=
  (tailSetDone.slice (a:=60) (m:=1) (by decide +kernel)).of_first
def q102xInput : Cubes := tailSetInput.drop 61
theorem q102xDone : Solved pMiddleOne .small 81 1 q102xInput :=
  (tailSetDone.slice (a:=61) (m:=1) (by decide +kernel)).of_first
def q103xInput : Cubes := tailSetInput.drop 62
theorem q103xDone : Solved pMiddleOne .small 81 1 q103xInput :=
  (tailSetDone.slice (a:=62) (m:=1) (by decide +kernel)).of_first
def q104xInput : Cubes := tailSetInput.drop 63
theorem q104xDone : Solved pMiddleOne .small 81 1 q104xInput :=
  (tailSetDone.slice (a:=63) (m:=1) (by decide +kernel)).of_first
end FreeOrder.FullInfo.Packed.GenOneSmall
