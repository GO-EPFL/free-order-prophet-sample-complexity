import FreeOrder.FullInfo.AuxGrid.Page09
import FreeOrder.FullInfo.AuxGrid.Page13
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q47xRead1 : Source := ((Grid.page13824.discount.slice 0 1).append 1 (Grid.page14336.discount.slice 256 1))
private theorem q47xRead1Ok : q47xRead1.Valid 2 Sample.v :=
  ((Grid.verified13824.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified14336.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q47xRead2 : Source := ((Grid.page14336.discount.slice 256 1).append 1 (Grid.page15360.discount.slice 0 1))
private theorem q47xRead2Ok : q47xRead2.Valid 2 Sample.v :=
  ((Grid.verified14336.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified15360.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q47xRead3 : Source := (Grid.page1024.discount.pull 2 0x27136)
private theorem q47xRead3Ok : q47xRead3.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x27136)
private def q47xRead4 : Source := (Grid.page1024.discount.pull 2 0x27337)
private theorem q47xRead4Ok : q47xRead4.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x27337)
private def q47xRead5 : Source := (Grid.page1024.discount.slice 18 2)
private theorem q47xRead5Ok : q47xRead5.Valid 2 Sample.v :=
  (Grid.verified1024.1.slice (i:=18) (m:=2) (by decide +kernel))
private def q47xRead6 : Source := (Grid.page1024.discount.slice 19 2)
private theorem q47xRead6Ok : q47xRead6.Valid 2 Sample.v :=
  (Grid.verified1024.1.slice (i:=19) (m:=2) (by decide +kernel))
private def q47xRead7 : Source := (Grid.page0.discount.pull 2 0x36912)
private theorem q47xRead7Ok : q47xRead7.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x36912)
private def q47xRead8 : Source := ((Grid.page4608.discount.slice 156 1).append 1 (Grid.page5120.discount.slice 412 1))
private theorem q47xRead8Ok : q47xRead8.Valid 2 Sample.v :=
  ((Grid.verified4608.1.slice (i:=156) (m:=1) (by decide +kernel)).append (Grid.verified5120.1.slice (i:=412) (m:=1) (by decide +kernel)))
private def q47xRead9 : Source := (Grid.aux9728.phi.pull 2 0xc663)
private theorem q47xRead9Ok : q47xRead9.Valid 2 Sample.phi :=
  (Grid.certified9728.phi.short 2 0xc663 (by decide +kernel))
private def q47xRead10 : Source := (Grid.aux9728.dphi.pull 2 0xc663)
private theorem q47xRead10Ok : q47xRead10.Valid 2 Sample.dphi :=
  (Grid.certified9728.dphi.short 2 0xc663 (by decide +kernel))
private def q47xRead11 : Source := (Grid.aux9728.dphi.pull 2 0xc864)
private theorem q47xRead11Ok : q47xRead11.Valid 2 Sample.dphi :=
  (Grid.certified9728.dphi.short 2 0xc864 (by decide +kernel))
private def q47xRead12 : Source := ((Grid.aux13312.phi.slice 238 1).append 1 (Grid.aux14080.phi.slice 75 1))
private theorem q47xRead12Ok : q47xRead12.Valid 2 Sample.phi :=
  ((Grid.certified13312.phi.slice (i:=238) (m:=1) (by decide +kernel)).append (Grid.certified14080.phi.slice (i:=75) (m:=1) (by decide +kernel)))
private def q47xRead13 : Source := ((Grid.aux13312.dphi.slice 238 1).append 1 (Grid.aux14080.dphi.slice 75 1))
private theorem q47xRead13Ok : q47xRead13.Valid 2 Sample.dphi :=
  ((Grid.certified13312.dphi.slice (i:=238) (m:=1) (by decide +kernel)).append (Grid.certified14080.dphi.slice (i:=75) (m:=1) (by decide +kernel)))
private def q47xRead14 : Source := ((Grid.aux13312.dphi.slice 239 1).append 1 (Grid.aux14080.dphi.slice 76 1))
private theorem q47xRead14Ok : q47xRead14.Valid 2 Sample.dphi :=
  ((Grid.certified13312.dphi.slice (i:=239) (m:=1) (by decide +kernel)).append (Grid.certified14080.dphi.slice (i:=76) (m:=1) (by decide +kernel)))
private def q47xRead15 : Source := (Grid.aux9728.sinc.pull 2 0xc663)
private theorem q47xRead15Ok : q47xRead15.Valid 2 Sample.sinc :=
  (Grid.certified9728.sinc.short 2 0xc663 (by decide +kernel))
private def q47xRead16 : Source := ((Grid.aux13312.sinc.slice 239 1).append 1 (Grid.aux14080.sinc.slice 76 1))
private theorem q47xRead16Ok : q47xRead16.Valid 2 Sample.sinc :=
  ((Grid.certified13312.sinc.slice (i:=239) (m:=1) (by decide +kernel)).append (Grid.certified14080.sinc.slice (i:=76) (m:=1) (by decide +kernel)))
private def q47xRead17 : Source := (Grid.aux9728.th.pull 2 0xc663)
private theorem q47xRead17Ok : q47xRead17.Valid 2 Sample.th :=
  (Grid.certified9728.th.short 2 0xc663 (by decide +kernel))
private def q47xRead18 : Source := ((Grid.aux13312.th.slice 239 1).append 1 (Grid.aux14080.th.slice 76 1))
private theorem q47xRead18Ok : q47xRead18.Valid 2 Sample.th :=
  ((Grid.certified13312.th.slice (i:=239) (m:=1) (by decide +kernel)).append (Grid.certified14080.th.slice (i:=76) (m:=1) (by decide +kernel)))
def q47xInput : Cubes := ⟨⟨⟨0x040003900000000000000000000000000400036000000000,true⟩,⟨0x040003c00000000000000000000000000400039000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000999999999900000000000000000400009999999999,true⟩⟩,⟨⟨0x040004ff9c2aaab00000000000000000040004ff9c2aaab0,true⟩,⟨0x040005c283aaaab10000000000000000040005c283aaaab1,true⟩⟩,⟨⟨0x040000c06d3b73270000000000000000040000c06d3b7327,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩⟩
def q47xContract : ContractData := ⟨⟨q47xRead1,q47xRead2⟩,⟨⟨0x040000538000000000000000000000000400005360000000,true⟩,⟨q47xRead3,q47xRead4⟩⟩,⟨⟨0x040000413000000000000000000000000400004120000000,true⟩,⟨q47xRead5,q47xRead6⟩⟩,⟨0x040001aaaaaaaaac0000000000000000040001aaaaaaaaac,0x040002155555555800000000000000000400021555555558⟩,⟨q47xRead7,q47xRead8⟩,⟨⟨q47xRead9,⟨q47xRead10,q47xRead11⟩⟩,⟨q47xRead12,⟨q47xRead13,q47xRead14⟩⟩⟩,⟨q47xRead15,q47xRead16⟩,⟨q47xRead17,q47xRead18⟩,⟨⟨0x040001126a4efe9600000000000000000400011bb3607291,0x04000535375518e70000000000000000040007fc502dcdd8⟩,⟨0x040000e0b1a9a68f0000000000000000040000dc7751b094,0x040001a7997bd1dc0000000000000000040001965b636ada⟩,⟨0x0400002c7221571a00000000000000000400002c7221571a,0x040000333731ce0d0000000000000000040000333731ce0d⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x0400016a2352227c00000000000000000400016a2352227c,true⟩⟩⟩
theorem q47xContractValid : q47xContract.Valid 2 := ⟨⟨q47xRead1Ok,q47xRead2Ok⟩,⟨q47xRead3Ok,q47xRead4Ok⟩,⟨q47xRead5Ok,q47xRead6Ok⟩,⟨q47xRead7Ok,q47xRead8Ok⟩,⟨⟨q47xRead9Ok,⟨q47xRead10Ok,q47xRead11Ok⟩⟩,⟨q47xRead12Ok,⟨q47xRead13Ok,q47xRead14Ok⟩⟩⟩,⟨q47xRead15Ok,q47xRead16Ok⟩,⟨q47xRead17Ok,q47xRead18Ok⟩⟩
def q47xLeft : Cubes := ⟨⟨⟨0x040003900000000000000000000000000400036000000000,true⟩,⟨0x040003c00000000000000000000000000400039000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x0400008a3d70a3d600000000000000000400008a3d70a3d6,true⟩⟩,⟨⟨0x040004ff9c2aaab00000000000000000040004ff9c2aaab0,true⟩,⟨0x040005c283aaaab10000000000000000040005c283aaaab1,true⟩⟩,⟨⟨0x040000c06d3b73270000000000000000040000c06d3b7327,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩⟩
def q47xRight : Cubes := ⟨⟨⟨0x040003900000000000000000000000000400036000000000,true⟩,⟨0x040003c00000000000000000000000000400039000000000,true⟩⟩,⟨⟨0x0400008a3d70a3d600000000000000000400008a3d70a3d6,true⟩,⟨0x040000999999999900000000000000000400009999999999,true⟩⟩,⟨⟨0x040004ff9c2aaab00000000000000000040004ff9c2aaab0,true⟩,⟨0x040005c283aaaab10000000000000000040005c283aaaab1,true⟩⟩,⟨⟨0x040000c06d3b73270000000000000000040000c06d3b7327,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩⟩
theorem q47xCheck : Quick.ContractData.branchTo q47xContract 2 .long q47xInput .a ⟨0x04000021d6ae7928000000000000000004000021d6ae7928,true⟩ ⟨0x040000400000000000000000000000000400004000000000,true⟩ q47xLeft q47xRight = true := by decide +kernel
theorem q47xDone (hl : Solved p13 .long 76 2 q47xLeft) (hr : Solved p13 .long 76 2 q47xRight) : Solved p13 .long 77 2 q47xInput := Quick.branchTo q47xContractValid q47xCheck hl hr
end FreeOrder.FullInfo.Packed.GenLong13
