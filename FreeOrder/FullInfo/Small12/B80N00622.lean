import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q148xRead1 : Source := (Grid.page0.discount.slice 0 1)
private theorem q148xRead1Ok : q148xRead1.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q148xRead2 : Source := (Grid.page512.discount.slice 256 1)
private theorem q148xRead2Ok : q148xRead2.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel))
private def q148xRead3 : Source := (Grid.page0.discount.slice 1 1)
private theorem q148xRead3Ok : q148xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel))
private def q148xRead4 : Source := (Grid.aux768.phi.slice 0 1)
private theorem q148xRead4Ok : q148xRead4.Valid 1 Sample.phi :=
  (Grid.certified768.phi.slice (i:=0) (m:=1) (by decide +kernel))
private def q148xRead5 : Source := (Grid.aux768.dphi.slice 0 1)
private theorem q148xRead5Ok : q148xRead5.Valid 1 Sample.dphi :=
  (Grid.certified768.dphi.slice (i:=0) (m:=1) (by decide +kernel))
private def q148xRead6 : Source := (Grid.aux768.dphi.slice 1 1)
private theorem q148xRead6Ok : q148xRead6.Valid 1 Sample.dphi :=
  (Grid.certified768.dphi.slice (i:=1) (m:=1) (by decide +kernel))
private def q148xRead7 : Source := (Grid.aux768.sinc.slice 0 1)
private theorem q148xRead7Ok : q148xRead7.Valid 1 Sample.sinc :=
  (Grid.certified768.sinc.slice (i:=0) (m:=1) (by decide +kernel))
private def q148xRead8 : Source := (Grid.aux768.sinc.slice 1 1)
private theorem q148xRead8Ok : q148xRead8.Valid 1 Sample.sinc :=
  (Grid.certified768.sinc.slice (i:=1) (m:=1) (by decide +kernel))
private def q148xRead9 : Source := (Grid.aux768.th.slice 0 1)
private theorem q148xRead9Ok : q148xRead9.Valid 1 Sample.th :=
  (Grid.certified768.th.slice (i:=0) (m:=1) (by decide +kernel))
private def q148xRead10 : Source := (Grid.aux768.th.slice 1 1)
private theorem q148xRead10Ok : q148xRead10.Valid 1 Sample.th :=
  (Grid.certified768.th.slice (i:=1) (m:=1) (by decide +kernel))
def q148xInput : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x0400003000000000,true⟩⟩,⟨⟨0x04000063d70a3d70,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400008000000000,true⟩,⟨0x040000a000000002,true⟩⟩,⟨⟨0x04000010be75e60f,true⟩,⟨0x0400001981425f27,true⟩⟩⟩
def q148xContract : ContractData := ⟨⟨q148xRead1,q148xRead2⟩,⟨⟨0x0400000000000000,true⟩,⟨q148xRead1,q148xRead3⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q148xRead1,q148xRead3⟩⟩,⟨0x0400021555555553,0x040002906906906e⟩,⟨q148xRead1,q148xRead1⟩,⟨⟨q148xRead4,⟨q148xRead5,q148xRead6⟩⟩,⟨q148xRead4,⟨q148xRead5,q148xRead6⟩⟩⟩,⟨q148xRead7,q148xRead8⟩,⟨q148xRead9,q148xRead10⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x0400010aaaaaaaa8,0x0400014834834837⟩,⟨0x040002147ae147a8,0x0400020000000000⟩,⟨0x0400000000000000,true⟩,⟨0x0400007fd0221fdb,true⟩⟩⟩
theorem q148xContractValid : q148xContract.Valid 1 := ⟨⟨q148xRead1Ok,q148xRead2Ok⟩,⟨q148xRead1Ok,q148xRead3Ok⟩,⟨q148xRead1Ok,q148xRead3Ok⟩,⟨q148xRead1Ok,q148xRead1Ok⟩,⟨⟨q148xRead4Ok,⟨q148xRead5Ok,q148xRead6Ok⟩⟩,⟨q148xRead4Ok,⟨q148xRead5Ok,q148xRead6Ok⟩⟩⟩,⟨q148xRead7Ok,q148xRead8Ok⟩,⟨q148xRead9Ok,q148xRead10Ok⟩⟩
theorem q148xCheck : q148xContract.empty 1 .small q148xInput = true := by decide +kernel
theorem q148xDone  : Solved p12 .small 80 1 q148xInput := q148xContractValid.empty q148xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
