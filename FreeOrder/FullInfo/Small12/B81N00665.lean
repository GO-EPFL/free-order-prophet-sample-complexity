import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q170xRead1 : Source := (Grid.page0.discount.slice 0 1)
private theorem q170xRead1Ok : q170xRead1.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q170xRead2 : Source := (Grid.page512.discount.slice 256 1)
private theorem q170xRead2Ok : q170xRead2.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel))
private def q170xRead3 : Source := (Grid.page0.discount.slice 1 1)
private theorem q170xRead3Ok : q170xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel))
private def q170xRead4 : Source := (Grid.aux768.phi.slice 0 1)
private theorem q170xRead4Ok : q170xRead4.Valid 1 Sample.phi :=
  (Grid.certified768.phi.slice (i:=0) (m:=1) (by decide +kernel))
private def q170xRead5 : Source := (Grid.aux768.dphi.slice 0 1)
private theorem q170xRead5Ok : q170xRead5.Valid 1 Sample.dphi :=
  (Grid.certified768.dphi.slice (i:=0) (m:=1) (by decide +kernel))
private def q170xRead6 : Source := (Grid.aux768.dphi.slice 1 1)
private theorem q170xRead6Ok : q170xRead6.Valid 1 Sample.dphi :=
  (Grid.certified768.dphi.slice (i:=1) (m:=1) (by decide +kernel))
private def q170xRead7 : Source := (Grid.aux768.sinc.slice 0 1)
private theorem q170xRead7Ok : q170xRead7.Valid 1 Sample.sinc :=
  (Grid.certified768.sinc.slice (i:=0) (m:=1) (by decide +kernel))
private def q170xRead8 : Source := (Grid.aux768.sinc.slice 1 1)
private theorem q170xRead8Ok : q170xRead8.Valid 1 Sample.sinc :=
  (Grid.certified768.sinc.slice (i:=1) (m:=1) (by decide +kernel))
private def q170xRead9 : Source := (Grid.aux768.th.slice 0 1)
private theorem q170xRead9Ok : q170xRead9.Valid 1 Sample.th :=
  (Grid.certified768.th.slice (i:=0) (m:=1) (by decide +kernel))
private def q170xRead10 : Source := (Grid.aux768.th.slice 1 1)
private theorem q170xRead10Ok : q170xRead10.Valid 1 Sample.th :=
  (Grid.certified768.th.slice (i:=1) (m:=1) (by decide +kernel))
def q170xInput : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x0400003000000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x040000c000000000,true⟩,⟨0x0400010000000000,true⟩⟩,⟨⟨0x040000155daa6a82,true⟩,⟨0x04000035505a42d0,true⟩⟩⟩
def q170xContract : ContractData := ⟨⟨q170xRead1,q170xRead2⟩,⟨⟨0x0400000000000000,true⟩,⟨q170xRead1,q170xRead3⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q170xRead1,q170xRead3⟩⟩,⟨0x0400021555555553,0x040003555555555f⟩,⟨q170xRead1,q170xRead1⟩,⟨⟨q170xRead4,⟨q170xRead5,q170xRead6⟩⟩,⟨q170xRead4,⟨q170xRead5,q170xRead6⟩⟩⟩,⟨q170xRead7,q170xRead8⟩,⟨q170xRead9,q170xRead10⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x0400010aaaaaaaa8,0x040001aaaaaaaab0⟩,⟨0x0400019999999994,0x0400015555555556⟩,⟨0x0400000000000000,true⟩,⟨0x0400009c89d0c13f,true⟩⟩⟩
theorem q170xContractValid : q170xContract.Valid 1 := ⟨⟨q170xRead1Ok,q170xRead2Ok⟩,⟨q170xRead1Ok,q170xRead3Ok⟩,⟨q170xRead1Ok,q170xRead3Ok⟩,⟨q170xRead1Ok,q170xRead1Ok⟩,⟨⟨q170xRead4Ok,⟨q170xRead5Ok,q170xRead6Ok⟩⟩,⟨q170xRead4Ok,⟨q170xRead5Ok,q170xRead6Ok⟩⟩⟩,⟨q170xRead7Ok,q170xRead8Ok⟩,⟨q170xRead9Ok,q170xRead10Ok⟩⟩
theorem q170xCheck : q170xContract.empty 1 .small q170xInput = true := by decide +kernel
theorem q170xDone  : Solved p12 .small 81 1 q170xInput := q170xContractValid.empty q170xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
