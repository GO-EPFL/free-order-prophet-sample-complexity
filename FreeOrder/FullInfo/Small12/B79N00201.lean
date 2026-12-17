import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q124xRead1 : Source := (Grid.page0.discount.pull 2 0x0)
private theorem q124xRead1Ok : q124xRead1.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x0)
private def q124xRead2 : Source := (Grid.page0.discount.pull 2 0x30180)
private theorem q124xRead2Ok : q124xRead2.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x30180)
private def q124xRead3 : Source := (Grid.page0.discount.pull 2 0x201)
private theorem q124xRead3Ok : q124xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x201)
private def q124xRead4 : Source := (Grid.aux256.phi.pull 2 0x10080)
private theorem q124xRead4Ok : q124xRead4.Valid 2 Sample.phi :=
  (Grid.certified256.phi.short 2 0x10080 (by decide +kernel))
private def q124xRead5 : Source := (Grid.aux256.dphi.pull 2 0x10080)
private theorem q124xRead5Ok : q124xRead5.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0x10080 (by decide +kernel))
private def q124xRead6 : Source := (Grid.aux256.dphi.pull 2 0x10281)
private theorem q124xRead6Ok : q124xRead6.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0x10281 (by decide +kernel))
private def q124xRead7 : Source := (Grid.aux256.sinc.pull 2 0x10080)
private theorem q124xRead7Ok : q124xRead7.Valid 2 Sample.sinc :=
  (Grid.certified256.sinc.short 2 0x10080 (by decide +kernel))
private def q124xRead8 : Source := (Grid.aux256.sinc.pull 2 0x10281)
private theorem q124xRead8Ok : q124xRead8.Valid 2 Sample.sinc :=
  (Grid.certified256.sinc.short 2 0x10281 (by decide +kernel))
private def q124xRead9 : Source := (Grid.aux256.th.pull 2 0x10080)
private theorem q124xRead9Ok : q124xRead9.Valid 2 Sample.th :=
  (Grid.certified256.th.short 2 0x10080 (by decide +kernel))
private def q124xRead10 : Source := (Grid.aux256.th.pull 2 0x10281)
private theorem q124xRead10Ok : q124xRead10.Valid 2 Sample.th :=
  (Grid.certified256.th.short 2 0x10281 (by decide +kernel))
def q124xInput : Cubes := ⟨⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040000180000000000000000000000000400001800000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x04000063d70a3d7000000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x040000800000000000000000000000000400006000000000,true⟩,⟨0x040000a00000000200000000000000000400008000000000,true⟩⟩,⟨⟨0x04000010be75e60f00000000000000000400000c6608bdf2,true⟩,⟨0x0400001981425f2700000000000000000400001deab9e02a,true⟩⟩⟩
def q124xContract : ContractData := ⟨⟨q124xRead1,q124xRead2⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨q124xRead1,q124xRead3⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨q124xRead1,q124xRead3⟩⟩,⟨0x040002906906906d00000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f⟩,⟨q124xRead1,q124xRead1⟩,⟨⟨q124xRead4,⟨q124xRead5,q124xRead6⟩⟩,⟨q124xRead4,⟨q124xRead5,q124xRead6⟩⟩⟩,⟨q124xRead7,q124xRead8⟩,⟨q124xRead9,q124xRead10⟩,⟨⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,⟨0x040001483483483400000000000000000400010aaaaaaaa8,0x040001aaaaaaaab00000000000000000040001aaaaaaaab0⟩,⟨0x040003333333332800000000000000000400033333333328,0x04000200000000000000000000000000040002aaaaaaaaab⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x0400007ff4022a0600000000000000000400006ecf891318,true⟩⟩⟩
theorem q124xContractValid : q124xContract.Valid 2 := ⟨⟨q124xRead1Ok,q124xRead2Ok⟩,⟨q124xRead1Ok,q124xRead3Ok⟩,⟨q124xRead1Ok,q124xRead3Ok⟩,⟨q124xRead1Ok,q124xRead1Ok⟩,⟨⟨q124xRead4Ok,⟨q124xRead5Ok,q124xRead6Ok⟩⟩,⟨q124xRead4Ok,⟨q124xRead5Ok,q124xRead6Ok⟩⟩⟩,⟨q124xRead7Ok,q124xRead8Ok⟩,⟨q124xRead9Ok,q124xRead10Ok⟩⟩
theorem q124xCheck : q124xContract.empty 2 .small q124xInput = true := by decide +kernel
theorem q124xDone  : Solved p12 .small 79 2 q124xInput := q124xContractValid.empty q124xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
