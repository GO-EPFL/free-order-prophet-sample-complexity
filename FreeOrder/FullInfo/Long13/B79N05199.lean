import FreeOrder.FullInfo.AuxGrid.Page45
import FreeOrder.FullInfo.AuxGrid.Page47
import FreeOrder.FullInfo.HighGrid.Tile49664
import FreeOrder.FullInfo.HighGrid.Tile86016
import FreeOrder.FullInfo.HighGrid.Tile88576
import FreeOrder.FullInfo.HighGrid.Tile91648
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page22
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page44
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.PriceGrid.Page46
import FreeOrder.FullInfo.PriceGrid.Page47
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q166xRead1 : Source := (((Grid.page90624.discount.slice 0 1).append 1 (Grid.page93696.discount.slice 0 1)).append 2 (Grid.page96768.discount.slice 0 1))
private theorem q166xRead1Ok : q166xRead1.Valid 3 Sample.v :=
  (((Grid.verified90624.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified93696.1.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified96768.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q166xRead2 : Source := (((Grid.page92160.discount.slice 0 1).append 1 (Grid.page95232.discount.slice 0 1)).append 2 (Grid.page98304.discount.slice 0 1))
private theorem q166xRead2Ok : q166xRead2.Valid 3 Sample.v :=
  (((Grid.verified92160.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified95232.1.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified98304.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q166xRead3 : Source := (Grid.page1024.discount.pull 3 0x4ee773b)
private theorem q166xRead3Ok : q166xRead3.Valid 3 Sample.v :=
  (Grid.verified1024.1.pullFull 3 0x4ee773b)
private def q166xRead4 : Source := (Grid.page1024.discount.pull 3 0x4f2793c)
private theorem q166xRead4Ok : q166xRead4.Valid 3 Sample.v :=
  (Grid.verified1024.1.pullFull 3 0x4f2793c)
private def q166xRead5 : Source := (Grid.page1024.discount.pull 3 0x582c16)
private theorem q166xRead5Ok : q166xRead5.Valid 3 Sample.v :=
  (Grid.verified1024.1.pullFull 3 0x582c16)
private def q166xRead6 : Source := (Grid.page1024.discount.pull 3 0x5c2e17)
private theorem q166xRead6Ok : q166xRead6.Valid 3 Sample.v :=
  (Grid.verified1024.1.pullFull 3 0x5c2e17)
private def q166xRead7 : Source := ((Grid.page4096.discount.slice 377 1).append 1 (Grid.page4608.discount.pull 2 0x1f239))
private theorem q166xRead7Ok : q166xRead7.Valid 3 Sample.v :=
  ((Grid.verified4096.1.slice (i:=377) (m:=1) (by decide +kernel)).append (Grid.verified4608.1.pullFull 2 0x1f239))
private def q166xRead8 : Source := (((Grid.page45056.discount.slice 376 1).append 1 (Grid.page46592.discount.slice 376 1)).append 2 (Grid.page48128.discount.slice 376 1))
private theorem q166xRead8Ok : q166xRead8.Valid 3 Sample.v :=
  (((Grid.verified45056.1.slice (i:=376) (m:=1) (by decide +kernel)).append (Grid.verified46592.1.slice (i:=376) (m:=1) (by decide +kernel))).append (Grid.verified48128.1.slice (i:=376) (m:=1) (by decide +kernel)))
private def q166xRead9 : Source := (((Grid.aux46592.phi.slice 135 1).append 1 (Grid.aux48128.phi.slice 135 1)).append 2 (Grid.aux49664.phi.slice 135 1))
private theorem q166xRead9Ok : q166xRead9.Valid 3 Sample.phi :=
  (((Grid.certified46592.phi.slice (i:=135) (m:=1) (by decide +kernel)).append (Grid.certified48128.phi.slice (i:=135) (m:=1) (by decide +kernel))).append (Grid.certified49664.phi.slice (i:=135) (m:=1) (by decide +kernel)))
private def q166xRead10 : Source := (((Grid.aux46592.dphi.slice 135 1).append 1 (Grid.aux48128.dphi.slice 135 1)).append 2 (Grid.aux49664.dphi.slice 135 1))
private theorem q166xRead10Ok : q166xRead10.Valid 3 Sample.dphi :=
  (((Grid.certified46592.dphi.slice (i:=135) (m:=1) (by decide +kernel)).append (Grid.certified48128.dphi.slice (i:=135) (m:=1) (by decide +kernel))).append (Grid.certified49664.dphi.slice (i:=135) (m:=1) (by decide +kernel)))
private def q166xRead11 : Source := (((Grid.aux46592.dphi.slice 136 1).append 1 (Grid.aux48128.dphi.slice 136 1)).append 2 (Grid.aux49664.dphi.slice 136 1))
private theorem q166xRead11Ok : q166xRead11.Valid 3 Sample.dphi :=
  (((Grid.certified46592.dphi.slice (i:=136) (m:=1) (by decide +kernel)).append (Grid.certified48128.dphi.slice (i:=136) (m:=1) (by decide +kernel))).append (Grid.certified49664.dphi.slice (i:=136) (m:=1) (by decide +kernel)))
private def q166xRead12 : Source := (((Grid.aux86016.phi.slice 134 1).append 1 (Grid.aux88832.phi.slice 198 1)).append 2 (Grid.aux91904.phi.slice 6 1))
private theorem q166xRead12Ok : q166xRead12.Valid 3 Sample.phi :=
  (((Grid.certified86016.phi.slice (i:=134) (m:=1) (by decide +kernel)).append (Grid.certified88832.phi.slice (i:=198) (m:=1) (by decide +kernel))).append (Grid.certified91904.phi.slice (i:=6) (m:=1) (by decide +kernel)))
private def q166xRead13 : Source := (((Grid.aux86016.dphi.slice 134 1).append 1 (Grid.aux88832.dphi.slice 198 1)).append 2 (Grid.aux91904.dphi.slice 6 1))
private theorem q166xRead13Ok : q166xRead13.Valid 3 Sample.dphi :=
  (((Grid.certified86016.dphi.slice (i:=134) (m:=1) (by decide +kernel)).append (Grid.certified88832.dphi.slice (i:=198) (m:=1) (by decide +kernel))).append (Grid.certified91904.dphi.slice (i:=6) (m:=1) (by decide +kernel)))
private def q166xRead14 : Source := (((Grid.aux86016.dphi.slice 135 1).append 1 (Grid.aux88832.dphi.slice 199 1)).append 2 (Grid.aux91904.dphi.slice 7 1))
private theorem q166xRead14Ok : q166xRead14.Valid 3 Sample.dphi :=
  (((Grid.certified86016.dphi.slice (i:=135) (m:=1) (by decide +kernel)).append (Grid.certified88832.dphi.slice (i:=199) (m:=1) (by decide +kernel))).append (Grid.certified91904.dphi.slice (i:=7) (m:=1) (by decide +kernel)))
private def q166xRead15 : Source := (((Grid.aux46592.sinc.slice 135 1).append 1 (Grid.aux48128.sinc.slice 135 1)).append 2 (Grid.aux49664.sinc.slice 135 1))
private theorem q166xRead15Ok : q166xRead15.Valid 3 Sample.sinc :=
  (((Grid.certified46592.sinc.slice (i:=135) (m:=1) (by decide +kernel)).append (Grid.certified48128.sinc.slice (i:=135) (m:=1) (by decide +kernel))).append (Grid.certified49664.sinc.slice (i:=135) (m:=1) (by decide +kernel)))
private def q166xRead16 : Source := (((Grid.aux86016.sinc.slice 135 1).append 1 (Grid.aux88832.sinc.slice 199 1)).append 2 (Grid.aux91904.sinc.slice 7 1))
private theorem q166xRead16Ok : q166xRead16.Valid 3 Sample.sinc :=
  (((Grid.certified86016.sinc.slice (i:=135) (m:=1) (by decide +kernel)).append (Grid.certified88832.sinc.slice (i:=199) (m:=1) (by decide +kernel))).append (Grid.certified91904.sinc.slice (i:=7) (m:=1) (by decide +kernel)))
private def q166xRead17 : Source := (((Grid.aux46592.th.slice 135 1).append 1 (Grid.aux48128.th.slice 135 1)).append 2 (Grid.aux49664.th.slice 135 1))
private theorem q166xRead17Ok : q166xRead17.Valid 3 Sample.th :=
  (((Grid.certified46592.th.slice (i:=135) (m:=1) (by decide +kernel)).append (Grid.certified48128.th.slice (i:=135) (m:=1) (by decide +kernel))).append (Grid.certified49664.th.slice (i:=135) (m:=1) (by decide +kernel)))
private def q166xRead18 : Source := (((Grid.aux86016.th.slice 135 1).append 1 (Grid.aux88832.th.slice 199 1)).append 2 (Grid.aux91904.th.slice 7 1))
private theorem q166xRead18Ok : q166xRead18.Valid 3 Sample.th :=
  (((Grid.certified86016.th.slice (i:=135) (m:=1) (by decide +kernel)).append (Grid.certified88832.th.slice (i:=199) (m:=1) (by decide +kernel))).append (Grid.certified91904.th.slice (i:=7) (m:=1) (by decide +kernel)))
def q166xInput : Cubes := ⟨⟨⟨0x040017a0000000000000000000000000040016e00000000000000000000000000400162000000000,true⟩,⟨0x04001800000000000000000000000000040017400000000000000000000000000400168000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x04000099999999990000000000000000040000999999999900000000000000000400009999999999,true⟩⟩,⟨⟨0x040019544000002000000000000000000400188c4000001f0000000000000000040017c44000001e,true⟩,⟨0x0400256606aaaada00000000000000000400243a06aaaad900000000000000000400230e06aaaad7,true⟩⟩,⟨⟨0x0400000000f84b18000000000000000004000000016a28a900000000000000000400000002143890,true⟩,⟨0x04000040007c258e00000000000000000400004000b5145a000000000000000004000040010a1c55,true⟩⟩⟩
def q166xContract : ContractData := ⟨⟨q166xRead1,q166xRead2⟩,⟨⟨0x04000053b0000000000000000000000004000053b0000000000000000000000004000053b0000000,true⟩,⟨q166xRead3,q166xRead4⟩⟩,⟨⟨0x04000041600000000000000000000000040000416000000000000000000000000400004160000000,true⟩,⟨q166xRead5,q166xRead6⟩⟩,⟨0x040001aaaaaaaaac0000000000000000040001aaaaaaaaac0000000000000000040001aaaaaaaaac,0x04000215555555580000000000000000040002155555555800000000000000000400021555555558⟩,⟨q166xRead7,q166xRead8⟩,⟨⟨q166xRead9,⟨q166xRead10,q166xRead11⟩⟩,⟨q166xRead12,⟨q166xRead13,q166xRead14⟩⟩⟩,⟨q166xRead15,q166xRead16⟩,⟨q166xRead17,q166xRead18⟩,⟨⟨0x040001000000003800000000000000000400010000000078000000000000000004000100000000ff,0x0400011a590d2bf800000000000000000400011d3bb12bda0000000000000000040001207885bd92⟩,⟨0x040000b9fb5a7f8d0000000000000000040000b78371b3b10000000000000000040000b4f5ad3c59,0x0400012f7dedb66900000000000000000400012ed3681ddb00000000000000000400012e15e1cdb2⟩,⟨0x04000006d85e2f50000000000000000004000007110de1bc0000000000000000040000074d87d348,0x0400000a1b612bbc00000000000000000400000a6db976dd00000000000000000400000ac57ba682⟩,⟨0x040000c1df18a3070000000000000000040000c2dc0abce00000000000000000040000c3f65abcc6,true⟩,⟨0x040001c0fce9336d0000000000000000040001c0df878ec80000000000000000040001c0c01a0cbb,true⟩⟩⟩
theorem q166xContractValid : q166xContract.Valid 3 := ⟨⟨q166xRead1Ok,q166xRead2Ok⟩,⟨q166xRead3Ok,q166xRead4Ok⟩,⟨q166xRead5Ok,q166xRead6Ok⟩,⟨q166xRead7Ok,q166xRead8Ok⟩,⟨⟨q166xRead9Ok,⟨q166xRead10Ok,q166xRead11Ok⟩⟩,⟨q166xRead12Ok,⟨q166xRead13Ok,q166xRead14Ok⟩⟩⟩,⟨q166xRead15Ok,q166xRead16Ok⟩,⟨q166xRead17Ok,q166xRead18Ok⟩⟩
theorem q166xCheck : Wide.empty q166xContract 3 .long q166xInput = true := by decide +kernel
theorem q166xDone  : Solved p13 .long 79 3 q166xInput := Wide.empty_correct q166xContractValid q166xCheck
end FreeOrder.FullInfo.Packed.GenLong13
