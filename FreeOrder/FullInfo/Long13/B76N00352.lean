import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.AuxGrid.Page03
import FreeOrder.FullInfo.AuxGrid.Page04
import FreeOrder.FullInfo.AuxGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q15xRead1 : Source := (((Grid.page6144.discount.slice 0 1).append 1 (Grid.page5120.discount.slice 256 1)).append 2 (Grid.page12288.discount.slice 0 1))
private theorem q15xRead1Ok : q15xRead1.Valid 3 Sample.v :=
  (((Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified5120.1.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q15xRead2 : Source := (((Grid.page6656.discount.slice 256 1).append 1 (Grid.page6144.discount.slice 0 1)).append 2 (Grid.page12800.discount.slice 256 1))
private theorem q15xRead2Ok : q15xRead2.Valid 3 Sample.v :=
  (((Grid.verified6656.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified12800.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q15xRead3 : Source := (Grid.page1024.discount.pull 3 0x4c4607f)
private theorem q15xRead3Ok : q15xRead3.Valid 3 Sample.v :=
  (Grid.verified1024.1.pullFull 3 0x4c4607f)
private def q15xRead4 : Source := (Grid.page1024.discount.pull 3 0x4c86280)
private theorem q15xRead4Ok : q15xRead4.Valid 3 Sample.v :=
  (Grid.verified1024.1.pullFull 3 0x4c86280)
private def q15xRead5 : Source := ((Grid.page512.discount.pull 2 0x25972).append 2 (Grid.page1024.discount.slice 13 1))
private theorem q15xRead5Ok : q15xRead5.Valid 3 Sample.v :=
  ((Grid.verified512.1.pullFull 2 0x25972).append (Grid.verified1024.1.slice (i:=13) (m:=1) (by decide +kernel)))
private def q15xRead6 : Source := ((Grid.page512.discount.pull 2 0x25b73).append 2 (Grid.page1024.discount.slice 14 1))
private theorem q15xRead6Ok : q15xRead6.Valid 3 Sample.v :=
  ((Grid.verified512.1.pullFull 2 0x25b73).append (Grid.verified1024.1.slice (i:=14) (m:=1) (by decide +kernel)))
private def q15xRead7 : Source := (((Grid.page2560.discount.slice 77 1).append 1 (Grid.page1536.discount.slice 199 1)).append 2 (Grid.page5632.discount.slice 220 1))
private theorem q15xRead7Ok : q15xRead7.Valid 3 Sample.v :=
  (((Grid.verified2560.1.slice (i:=77) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=199) (m:=1) (by decide +kernel))).append (Grid.verified5632.1.slice (i:=220) (m:=1) (by decide +kernel)))
private def q15xRead8 : Source := (((Grid.page4096.discount.slice 430 1).append 1 (Grid.page3584.discount.slice 120 1)).append 2 (Grid.page8192.discount.slice 511 1))
private theorem q15xRead8Ok : q15xRead8.Valid 3 Sample.v :=
  (((Grid.verified4096.1.slice (i:=430) (m:=1) (by decide +kernel)).append (Grid.verified3584.1.slice (i:=120) (m:=1) (by decide +kernel))).append (Grid.verified8192.1.slice (i:=511) (m:=1) (by decide +kernel)))
private def q15xRead9 : Source := ((Grid.aux2304.phi.pull 2 0x10e51).append 2 (Grid.aux4352.phi.slice 0 1))
private theorem q15xRead9Ok : q15xRead9.Valid 3 Sample.phi :=
  ((Grid.certified2304.phi.short 2 0x10e51 (by decide +kernel)).append (Grid.certified4352.phi.slice (i:=0) (m:=1) (by decide +kernel)))
private def q15xRead10 : Source := ((Grid.aux2304.dphi.pull 2 0x10e51).append 2 (Grid.aux4352.dphi.slice 0 1))
private theorem q15xRead10Ok : q15xRead10.Valid 3 Sample.dphi :=
  ((Grid.certified2304.dphi.short 2 0x10e51 (by decide +kernel)).append (Grid.certified4352.dphi.slice (i:=0) (m:=1) (by decide +kernel)))
private def q15xRead11 : Source := ((Grid.aux2304.dphi.pull 2 0x11052).append 2 (Grid.aux4352.dphi.slice 1 1))
private theorem q15xRead11Ok : q15xRead11.Valid 3 Sample.dphi :=
  ((Grid.certified2304.dphi.short 2 0x11052 (by decide +kernel)).append (Grid.certified4352.dphi.slice (i:=1) (m:=1) (by decide +kernel)))
private def q15xRead12 : Source := (((Grid.aux3328.phi.slice 178 1).append 1 (Grid.aux3584.phi.slice 56 1)).append 2 (Grid.aux6400.phi.slice 35 1))
private theorem q15xRead12Ok : q15xRead12.Valid 3 Sample.phi :=
  (((Grid.certified3328.phi.slice (i:=178) (m:=1) (by decide +kernel)).append (Grid.certified3584.phi.slice (i:=56) (m:=1) (by decide +kernel))).append (Grid.certified6400.phi.slice (i:=35) (m:=1) (by decide +kernel)))
private def q15xRead13 : Source := (((Grid.aux3328.dphi.slice 178 1).append 1 (Grid.aux3584.dphi.slice 56 1)).append 2 (Grid.aux6400.dphi.slice 35 1))
private theorem q15xRead13Ok : q15xRead13.Valid 3 Sample.dphi :=
  (((Grid.certified3328.dphi.slice (i:=178) (m:=1) (by decide +kernel)).append (Grid.certified3584.dphi.slice (i:=56) (m:=1) (by decide +kernel))).append (Grid.certified6400.dphi.slice (i:=35) (m:=1) (by decide +kernel)))
private def q15xRead14 : Source := (((Grid.aux3328.dphi.slice 179 1).append 1 (Grid.aux3584.dphi.slice 57 1)).append 2 (Grid.aux6400.dphi.slice 36 1))
private theorem q15xRead14Ok : q15xRead14.Valid 3 Sample.dphi :=
  (((Grid.certified3328.dphi.slice (i:=179) (m:=1) (by decide +kernel)).append (Grid.certified3584.dphi.slice (i:=57) (m:=1) (by decide +kernel))).append (Grid.certified6400.dphi.slice (i:=36) (m:=1) (by decide +kernel)))
private def q15xRead15 : Source := ((Grid.aux2304.sinc.pull 2 0x10e51).append 2 (Grid.aux4352.sinc.slice 0 1))
private theorem q15xRead15Ok : q15xRead15.Valid 3 Sample.sinc :=
  ((Grid.certified2304.sinc.short 2 0x10e51 (by decide +kernel)).append (Grid.certified4352.sinc.slice (i:=0) (m:=1) (by decide +kernel)))
private def q15xRead16 : Source := (((Grid.aux3328.sinc.slice 179 1).append 1 (Grid.aux3584.sinc.slice 57 1)).append 2 (Grid.aux6400.sinc.slice 36 1))
private theorem q15xRead16Ok : q15xRead16.Valid 3 Sample.sinc :=
  (((Grid.certified3328.sinc.slice (i:=179) (m:=1) (by decide +kernel)).append (Grid.certified3584.sinc.slice (i:=57) (m:=1) (by decide +kernel))).append (Grid.certified6400.sinc.slice (i:=36) (m:=1) (by decide +kernel)))
private def q15xRead17 : Source := ((Grid.aux2304.th.pull 2 0x10e51).append 2 (Grid.aux4352.th.slice 0 1))
private theorem q15xRead17Ok : q15xRead17.Valid 3 Sample.th :=
  ((Grid.certified2304.th.short 2 0x10e51 (by decide +kernel)).append (Grid.certified4352.th.slice (i:=0) (m:=1) (by decide +kernel)))
private def q15xRead18 : Source := (((Grid.aux3328.th.slice 179 1).append 1 (Grid.aux3584.th.slice 57 1)).append 2 (Grid.aux6400.th.slice 36 1))
private theorem q15xRead18Ok : q15xRead18.Valid 3 Sample.th :=
  (((Grid.certified3328.th.slice (i:=179) (m:=1) (by decide +kernel)).append (Grid.certified3584.th.slice (i:=57) (m:=1) (by decide +kernel))).append (Grid.certified6400.th.slice (i:=36) (m:=1) (by decide +kernel)))
def q15xInput : Cubes := ⟨⟨⟨0x04000300000000000000000000000000040001500000000000000000000000000400018000000000,true⟩,⟨0x0400033000000000000000000000000004000180000000000000000000000000040001b000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x04000099999999990000000000000000040000999999999900000000000000000400009999999999,true⟩⟩,⟨⟨0x04000236c3c0000100000000000000000400013d9eaaaaab000000000000000004000136a56aaaab,true⟩,⟨0x0400029e5a55555700000000000000000400017b3d55555600000000000000000400016d4ad55556,true⟩⟩,⟨⟨0x040000c06d3b732700000000000000000400004c25197bf300000000000000000400002c53eb5900,true⟩,⟨0x040001000000000000000000000000000400006a1eea91f5000000000000000004000048b9cd6b7d,true⟩⟩⟩
def q15xContract : ContractData := ⟨⟨q15xRead1,q15xRead2⟩,⟨⟨0x040000531000000000000000000000000400004300000000000000000000000004000047f0000000,true⟩,⟨q15xRead3,q15xRead4⟩⟩,⟨⟨0x04000040d0000000000000000000000004000032c000000000000000000000000400003720000000,true⟩,⟨q15xRead5,q15xRead6⟩⟩,⟨0x040001aaaaaaaaac0000000000000000040001aaaaaaaaac0000000000000000040001aaaaaaaaac,0x04000215555555580000000000000000040002155555555800000000000000000400021555555558⟩,⟨q15xRead7,q15xRead8⟩,⟨⟨q15xRead9,⟨q15xRead10,q15xRead11⟩⟩,⟨q15xRead12,⟨q15xRead13,q15xRead14⟩⟩⟩,⟨q15xRead15,q15xRead16⟩,⟨q15xRead17,q15xRead18⟩,⟨⟨0x04000103b4b3ab2d0000000000000000040001322868b96000000000000000000400011f8a7f8ef1,0x0400010f96cc71de0000000000000000040001bffe92ea860000000000000000040001618baed421⟩,⟨0x040000c5818f6392000000000000000004000083f82bd6620000000000000000040000976ab6b94c,0x04000111600c3c740000000000000000040000c24e7056d60000000000000000040000d8dd38c7d2⟩,⟨0x04000061c3709a560000000000000000040000accf1859b80000000000000000040000b368315c0b,0x04000073a1bbbd600000000000000000040000ce55b21cc20000000000000000040000d2f77ab4af⟩,⟨0x040000be2452606e0000000000000000040000f434f887130000000000000000040000d8f13fa588,true⟩,⟨0x0400011844ee31530000000000000000040000d9285b59260000000000000000040000d542742915,true⟩⟩⟩
theorem q15xContractValid : q15xContract.Valid 3 := ⟨⟨q15xRead1Ok,q15xRead2Ok⟩,⟨q15xRead3Ok,q15xRead4Ok⟩,⟨q15xRead5Ok,q15xRead6Ok⟩,⟨q15xRead7Ok,q15xRead8Ok⟩,⟨⟨q15xRead9Ok,⟨q15xRead10Ok,q15xRead11Ok⟩⟩,⟨q15xRead12Ok,⟨q15xRead13Ok,q15xRead14Ok⟩⟩⟩,⟨q15xRead15Ok,q15xRead16Ok⟩,⟨q15xRead17Ok,q15xRead18Ok⟩⟩
def q15xLeft : Cubes := ⟨⟨⟨0x04000300000000000000000000000000040001500000000000000000000000000400018000000000,true⟩,⟨0x0400033000000000000000000000000004000180000000000000000000000000040001b000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x0400008a3d70a3d600000000000000000400008a3d70a3d600000000000000000400008a3d70a3d6,true⟩⟩,⟨⟨0x04000236c3c0000100000000000000000400013d9eaaaaab000000000000000004000136a56aaaab,true⟩,⟨0x0400029e5a55555700000000000000000400017b3d55555600000000000000000400016d4ad55556,true⟩⟩,⟨⟨0x040000c06d3b732700000000000000000400004c25197bf30000000000000000040000336bf19772,true⟩,⟨0x040001000000000000000000000000000400006a1eea91f5000000000000000004000048b9cd6b7d,true⟩⟩⟩
def q15xRight : Cubes := ⟨⟨⟨0x04000300000000000000000000000000040001500000000000000000000000000400018000000000,true⟩,⟨0x0400033000000000000000000000000004000180000000000000000000000000040001b000000000,true⟩⟩,⟨⟨0x0400008a3d70a3d600000000000000000400008a3d70a3d600000000000000000400008a3d70a3d6,true⟩,⟨0x04000099999999990000000000000000040000999999999900000000000000000400009999999999,true⟩⟩,⟨⟨0x04000236c3c0000100000000000000000400013d9eaaaaab000000000000000004000136a56aaaab,true⟩,⟨0x0400029e5a55555700000000000000000400017b3d55555600000000000000000400016d4ad55556,true⟩⟩,⟨⟨0x040000c06d3b732700000000000000000400004c25197bf30000000000000000040000336bf19772,true⟩,⟨0x040001000000000000000000000000000400006a1eea91f5000000000000000004000048b9cd6b7d,true⟩⟩⟩
theorem q15xCheck : Quick.ContractData.branchTo q15xContract 3 .long q15xInput .a ⟨0x040000278f23d96a0000000000000000040000299873d3230000000000000000040000264be751fa,true⟩ ⟨0x040000400000000000000000000000000400003ace51eb84000000000000000004000038b6beb851,true⟩ q15xLeft q15xRight = true := by decide +kernel
theorem q15xDone (hl : Solved p13 .long 75 3 q15xLeft) (hr : Solved p13 .long 75 3 q15xRight) : Solved p13 .long 76 3 q15xInput := Quick.branchTo q15xContractValid q15xCheck hl hr
end FreeOrder.FullInfo.Packed.GenLong13
