import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q69xRead1 : Source := (Grid.page0.discount.pull 3 0x6000000)
private theorem q69xRead1Ok : q69xRead1.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x6000000)
private def q69xRead2 : Source := ((Grid.page0.discount.pull 2 0x180c0).append 2 (Grid.page512.discount.slice 64 1))
private theorem q69xRead2Ok : q69xRead2.Valid 3 Sample.v :=
  ((Grid.verified0.1.pullFull 2 0x180c0).append (Grid.verified512.1.slice (i:=64) (m:=1) (by decide +kernel)))
private def q69xRead3 : Source := (Grid.page0.discount.pull 3 0x0)
private theorem q69xRead3Ok : q69xRead3.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x0)
private def q69xRead4 : Source := (Grid.page0.discount.pull 3 0x40201)
private theorem q69xRead4Ok : q69xRead4.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x40201)
private def q69xRead5 : Source := ((Grid.aux0.phi.pull 2 0x180c0).append 2 (Grid.aux512.phi.slice 64 1))
private theorem q69xRead5Ok : q69xRead5.Valid 3 Sample.phi :=
  ((Grid.certified0.phi.short 2 0x180c0 (by decide +kernel)).append (Grid.certified512.phi.slice (i:=64) (m:=1) (by decide +kernel)))
private def q69xRead6 : Source := ((Grid.aux0.dphi.pull 2 0x180c0).append 2 (Grid.aux512.dphi.slice 64 1))
private theorem q69xRead6Ok : q69xRead6.Valid 3 Sample.dphi :=
  ((Grid.certified0.dphi.short 2 0x180c0 (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=64) (m:=1) (by decide +kernel)))
private def q69xRead7 : Source := ((Grid.aux0.dphi.pull 2 0x182c1).append 2 (Grid.aux512.dphi.slice 65 1))
private theorem q69xRead7Ok : q69xRead7.Valid 3 Sample.dphi :=
  ((Grid.certified0.dphi.short 2 0x182c1 (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=65) (m:=1) (by decide +kernel)))
private def q69xRead8 : Source := ((Grid.aux0.sinc.pull 2 0x180c0).append 2 (Grid.aux512.sinc.slice 64 1))
private theorem q69xRead8Ok : q69xRead8.Valid 3 Sample.sinc :=
  ((Grid.certified0.sinc.short 2 0x180c0 (by decide +kernel)).append (Grid.certified512.sinc.slice (i:=64) (m:=1) (by decide +kernel)))
private def q69xRead9 : Source := ((Grid.aux0.sinc.pull 2 0x182c1).append 2 (Grid.aux512.sinc.slice 65 1))
private theorem q69xRead9Ok : q69xRead9.Valid 3 Sample.sinc :=
  ((Grid.certified0.sinc.short 2 0x182c1 (by decide +kernel)).append (Grid.certified512.sinc.slice (i:=65) (m:=1) (by decide +kernel)))
private def q69xRead10 : Source := ((Grid.aux0.th.pull 2 0x180c0).append 2 (Grid.aux512.th.slice 64 1))
private theorem q69xRead10Ok : q69xRead10.Valid 3 Sample.th :=
  ((Grid.certified0.th.short 2 0x180c0 (by decide +kernel)).append (Grid.certified512.th.slice (i:=64) (m:=1) (by decide +kernel)))
private def q69xRead11 : Source := ((Grid.aux0.th.pull 2 0x182c1).append 2 (Grid.aux512.th.slice 65 1))
private theorem q69xRead11Ok : q69xRead11.Valid 3 Sample.th :=
  ((Grid.certified0.th.short 2 0x182c1 (by decide +kernel)).append (Grid.certified512.th.slice (i:=65) (m:=1) (by decide +kernel)))
def q69xInput : Cubes := ⟨⟨⟨0x04000018000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x040000240000000000000000000000000400000c0000000000000000000000000400000c00000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x04000063d70a3d70000000000000000004000063d70a3d7000000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x04000090000000010000000000000000040000400000000000000000000000000400003000000000,true⟩,⟨0x040000a0000000020000000000000000040000500000000100000000000000000400004000000000,true⟩⟩,⟨⟨0x04000012f550de20000000000000000004000008f6ad0603000000000000000004000006ae2a9f6f,true⟩,⟨0x0400001756ed827a00000000000000000400000d8d054cd600000000000000000400000fdac163a1,true⟩⟩⟩
def q69xContract : ContractData := ⟨⟨q69xRead1,q69xRead2⟩,⟨⟨0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨q69xRead3,q69xRead4⟩⟩,⟨⟨0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨q69xRead3,q69xRead4⟩⟩,⟨0x040002906906906d0000000000000000040002906906906d00000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f0000000000000000040003555555555f⟩,⟨q69xRead3,q69xRead3⟩,⟨⟨q69xRead5,⟨q69xRead6,q69xRead7⟩⟩,⟨q69xRead5,⟨q69xRead6,q69xRead7⟩⟩⟩,⟨q69xRead8,q69xRead9⟩,⟨q69xRead10,q69xRead11⟩,⟨⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,0x04000100000000000000000000000000040001000000000000000000000000000400010000000000⟩,⟨0x04000148348348340000000000000000040001483483483400000000000000000400010aaaaaaaa8,0x040001aaaaaaaab00000000000000000040001aaaaaaaab00000000000000000040001aaaaaaaab0⟩,⟨0x04000222222222190000000000000000040006666666663d0000000000000000040006666666663d,0x040001c71c71c71a0000000000000000040004000000000000000000000000000400055555555556⟩,⟨0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x04000087a71e9b5400000000000000000400005a805aa87f00000000000000000400004e60621c40,true⟩⟩⟩
theorem q69xContractValid : q69xContract.Valid 3 := ⟨⟨q69xRead1Ok,q69xRead2Ok⟩,⟨q69xRead3Ok,q69xRead4Ok⟩,⟨q69xRead3Ok,q69xRead4Ok⟩,⟨q69xRead3Ok,q69xRead3Ok⟩,⟨⟨q69xRead5Ok,⟨q69xRead6Ok,q69xRead7Ok⟩⟩,⟨q69xRead5Ok,⟨q69xRead6Ok,q69xRead7Ok⟩⟩⟩,⟨q69xRead8Ok,q69xRead9Ok⟩,⟨q69xRead10Ok,q69xRead11Ok⟩⟩
theorem q69xCheck : q69xContract.empty 3 .small q69xInput = true := by decide +kernel
theorem q69xDone  : Solved p12 .small 77 3 q69xInput := q69xContractValid.empty q69xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
