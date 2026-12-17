import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q14xRead1 : Source := (Grid.page0.discount.slice 0 1)
private theorem q14xRead1Ok : q14xRead1.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q14xRead2 : Source := (Grid.page0.discount.slice 96 1)
private theorem q14xRead2Ok : q14xRead2.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=96) (m:=1) (by decide +kernel))
private def q14xRead3 : Source := (Grid.page0.discount.slice 1 1)
private theorem q14xRead3Ok : q14xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel))
private def q14xRead4 : Source := (Grid.aux0.phi.slice 96 1)
private theorem q14xRead4Ok : q14xRead4.Valid 1 Sample.phi :=
  (Grid.certified0.phi.slice (i:=96) (m:=1) (by decide +kernel))
private def q14xRead5 : Source := (Grid.aux0.dphi.slice 96 1)
private theorem q14xRead5Ok : q14xRead5.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=96) (m:=1) (by decide +kernel))
private def q14xRead6 : Source := (Grid.aux0.dphi.slice 97 1)
private theorem q14xRead6Ok : q14xRead6.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=97) (m:=1) (by decide +kernel))
private def q14xRead7 : Source := (Grid.aux0.sinc.slice 96 1)
private theorem q14xRead7Ok : q14xRead7.Valid 1 Sample.sinc :=
  (Grid.certified0.sinc.slice (i:=96) (m:=1) (by decide +kernel))
private def q14xRead8 : Source := (Grid.aux0.sinc.slice 97 1)
private theorem q14xRead8Ok : q14xRead8.Valid 1 Sample.sinc :=
  (Grid.certified0.sinc.slice (i:=97) (m:=1) (by decide +kernel))
private def q14xRead9 : Source := (Grid.aux0.th.slice 96 1)
private theorem q14xRead9Ok : q14xRead9.Valid 1 Sample.th :=
  (Grid.certified0.th.slice (i:=96) (m:=1) (by decide +kernel))
private def q14xRead10 : Source := (Grid.aux0.th.slice 97 1)
private theorem q14xRead10Ok : q14xRead10.Valid 1 Sample.th :=
  (Grid.certified0.th.slice (i:=97) (m:=1) (by decide +kernel))
def q14xInput : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x0400000600000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x04000063d70a3d70,true⟩⟩,⟨⟨0x0400002000000000,true⟩,⟨0x0400002800000001,true⟩⟩,⟨⟨0x04000004a352bdca,true⟩,⟨0x0400000700361c12,true⟩⟩⟩
def q14xContract : ContractData := ⟨⟨q14xRead1,q14xRead2⟩,⟨⟨0x0400000000000000,true⟩,⟨q14xRead1,q14xRead3⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q14xRead1,q14xRead3⟩⟩,⟨0x040002906906906d,0x040003555555555f⟩,⟨q14xRead1,q14xRead1⟩,⟨⟨q14xRead4,⟨q14xRead5,q14xRead6⟩⟩,⟨q14xRead4,⟨q14xRead5,q14xRead6⟩⟩⟩,⟨q14xRead7,q14xRead8⟩,⟨q14xRead9,q14xRead10⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x0400014834834834,0x040001aaaaaaaab0⟩,⟨0x04000ccccccccc28,0x0400080000000000⟩,⟨0x0400000000000000,true⟩,⟨0x0400003fffa004d6,true⟩⟩⟩
theorem q14xContractValid : q14xContract.Valid 1 := ⟨⟨q14xRead1Ok,q14xRead2Ok⟩,⟨q14xRead1Ok,q14xRead3Ok⟩,⟨q14xRead1Ok,q14xRead3Ok⟩,⟨q14xRead1Ok,q14xRead1Ok⟩,⟨⟨q14xRead4Ok,⟨q14xRead5Ok,q14xRead6Ok⟩⟩,⟨q14xRead4Ok,⟨q14xRead5Ok,q14xRead6Ok⟩⟩⟩,⟨q14xRead7Ok,q14xRead8Ok⟩,⟨q14xRead9Ok,q14xRead10Ok⟩⟩
theorem q14xCheck : q14xContract.empty 1 .small q14xInput = true := by decide +kernel
theorem q14xDone  : Solved p12 .small 75 1 q14xInput := q14xContractValid.empty q14xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
