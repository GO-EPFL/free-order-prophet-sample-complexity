import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q164xRead1 : Source := (Grid.page2048.discount.slice 256 1)
private theorem q164xRead1Ok : q164xRead1.Valid 1 Sample.v :=
  (Grid.verified2048.1.slice (i:=256) (m:=1) (by decide +kernel))
private def q164xRead2 : Source := (Grid.page2560.discount.slice 128 1)
private theorem q164xRead2Ok : q164xRead2.Valid 1 Sample.v :=
  (Grid.verified2560.1.slice (i:=128) (m:=1) (by decide +kernel))
private def q164xRead3 : Source := (Grid.page0.discount.slice 345 1)
private theorem q164xRead3Ok : q164xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=345) (m:=1) (by decide +kernel))
private def q164xRead4 : Source := (Grid.page0.discount.slice 346 1)
private theorem q164xRead4Ok : q164xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=346) (m:=1) (by decide +kernel))
private def q164xRead5 : Source := (Grid.page0.discount.slice 297 1)
private theorem q164xRead5Ok : q164xRead5.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=297) (m:=1) (by decide +kernel))
private def q164xRead6 : Source := (Grid.page0.discount.slice 298 1)
private theorem q164xRead6Ok : q164xRead6.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=298) (m:=1) (by decide +kernel))
private def q164xRead7 : Source := (Grid.page0.discount.slice 0 1)
private theorem q164xRead7Ok : q164xRead7.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q164xRead8 : Source := (Grid.aux2304.phi.slice 87 1)
private theorem q164xRead8Ok : q164xRead8.Valid 1 Sample.phi :=
  (Grid.certified2304.phi.slice (i:=87) (m:=1) (by decide +kernel))
private def q164xRead9 : Source := (Grid.aux2304.dphi.slice 87 1)
private theorem q164xRead9Ok : q164xRead9.Valid 1 Sample.dphi :=
  (Grid.certified2304.dphi.slice (i:=87) (m:=1) (by decide +kernel))
private def q164xRead10 : Source := (Grid.aux2304.dphi.slice 88 1)
private theorem q164xRead10Ok : q164xRead10.Valid 1 Sample.dphi :=
  (Grid.certified2304.dphi.slice (i:=88) (m:=1) (by decide +kernel))
private def q164xRead11 : Source := (Grid.aux2304.sinc.slice 87 1)
private theorem q164xRead11Ok : q164xRead11.Valid 1 Sample.sinc :=
  (Grid.certified2304.sinc.slice (i:=87) (m:=1) (by decide +kernel))
private def q164xRead12 : Source := (Grid.aux2304.sinc.slice 88 1)
private theorem q164xRead12Ok : q164xRead12.Valid 1 Sample.sinc :=
  (Grid.certified2304.sinc.slice (i:=88) (m:=1) (by decide +kernel))
private def q164xRead13 : Source := (Grid.aux2304.th.slice 87 1)
private theorem q164xRead13Ok : q164xRead13.Valid 1 Sample.th :=
  (Grid.certified2304.th.slice (i:=87) (m:=1) (by decide +kernel))
private def q164xRead14 : Source := (Grid.aux2304.th.slice 88 1)
private theorem q164xRead14Ok : q164xRead14.Valid 1 Sample.th :=
  (Grid.certified2304.th.slice (i:=88) (m:=1) (by decide +kernel))
def q164xInput : Cubes := ⟨⟨⟨0x0400009000000000,true⟩,⟨0x040000a800000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400008a3d70a3d6,true⟩⟩,⟨⟨0x0400013d95555556,true⟩,⟨0x0400016954000002,true⟩⟩,⟨⟨0x04000037063b0b87,true⟩,⟨0x0400003df3a2ff2b,true⟩⟩⟩
def q164xContract : ContractData := ⟨⟨q164xRead1,q164xRead2⟩,⟨⟨0x0400001590000000,true⟩,⟨q164xRead3,q164xRead4⟩⟩,⟨⟨0x0400001290000000,true⟩,⟨q164xRead5,q164xRead6⟩⟩,⟨0x040001da12f684c1,0x0400021555555558⟩,⟨q164xRead7,q164xRead5⟩,⟨⟨q164xRead8,⟨q164xRead9,q164xRead10⟩⟩,⟨q164xRead8,⟨q164xRead9,q164xRead10⟩⟩⟩,⟨q164xRead11,q164xRead12⟩,⟨q164xRead13,q164xRead14⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x040000ed097b425e,0x040001145495364b⟩,⟨0x040000d2812cf4ac,0x040000ce5bc277f9⟩,⟨0x0400000000000000,true⟩,⟨0x040000c6d5200928,true⟩⟩⟩
theorem q164xContractValid : q164xContract.Valid 1 := ⟨⟨q164xRead1Ok,q164xRead2Ok⟩,⟨q164xRead3Ok,q164xRead4Ok⟩,⟨q164xRead5Ok,q164xRead6Ok⟩,⟨q164xRead7Ok,q164xRead5Ok⟩,⟨⟨q164xRead8Ok,⟨q164xRead9Ok,q164xRead10Ok⟩⟩,⟨q164xRead8Ok,⟨q164xRead9Ok,q164xRead10Ok⟩⟩⟩,⟨q164xRead11Ok,q164xRead12Ok⟩,⟨q164xRead13Ok,q164xRead14Ok⟩⟩
theorem q164xCheck : Quick.ContractData.empty q164xContract 1 .long q164xInput = true := by decide +kernel
theorem q164xDone  : Solved p13 .long 79 1 q164xInput := Quick.empty q164xContractValid q164xCheck
end FreeOrder.FullInfo.Packed.GenLong13
