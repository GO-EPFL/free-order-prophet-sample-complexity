import FreeOrder.FullInfo.AuxGrid.Page06
import FreeOrder.FullInfo.AuxGrid.Page08
import FreeOrder.FullInfo.AuxGrid.Page09
import FreeOrder.FullInfo.AuxGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q35xRead1 : Source := ((Grid.page9728.discount.slice 256 1).append 1 (Grid.page12288.discount.slice 0 1))
private theorem q35xRead1Ok : q35xRead1.Valid 2 Sample.v :=
  ((Grid.verified9728.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q35xRead2 : Source := ((Grid.page10752.discount.slice 0 1).append 1 (Grid.page12800.discount.slice 256 1))
private theorem q35xRead2Ok : q35xRead2.Valid 2 Sample.v :=
  ((Grid.verified10752.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified12800.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q35xRead3 : Source := (Grid.page1024.discount.pull 2 0x2631d)
private theorem q35xRead3Ok : q35xRead3.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x2631d)
private def q35xRead4 : Source := (Grid.page1024.discount.pull 2 0x2651e)
private theorem q35xRead4Ok : q35xRead4.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x2651e)
private def q35xRead5 : Source := (Grid.page1024.discount.pull 2 0x1c8d1)
private theorem q35xRead5Ok : q35xRead5.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x1c8d1)
private def q35xRead6 : Source := (Grid.page1024.discount.pull 2 0x1cad2)
private theorem q35xRead6Ok : q35xRead6.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x1cad2)
private def q35xRead7 : Source := (Grid.page512.discount.pull 2 0x292a9)
private theorem q35xRead7Ok : q35xRead7.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x292a9)
private def q35xRead8 : Source := ((Grid.page3584.discount.slice 361 1).append 1 (Grid.page4608.discount.slice 117 1))
private theorem q35xRead8Ok : q35xRead8.Valid 2 Sample.v :=
  ((Grid.verified3584.1.slice (i:=361) (m:=1) (by decide +kernel)).append (Grid.verified4608.1.slice (i:=117) (m:=1) (by decide +kernel)))
private def q35xRead9 : Source := ((Grid.aux6656.phi.slice 150 1).append 1 (Grid.aux8192.phi.slice 138 1))
private theorem q35xRead9Ok : q35xRead9.Valid 2 Sample.phi :=
  ((Grid.certified6656.phi.slice (i:=150) (m:=1) (by decide +kernel)).append (Grid.certified8192.phi.slice (i:=138) (m:=1) (by decide +kernel)))
private def q35xRead10 : Source := ((Grid.aux6656.dphi.slice 150 1).append 1 (Grid.aux8192.dphi.slice 138 1))
private theorem q35xRead10Ok : q35xRead10.Valid 2 Sample.dphi :=
  ((Grid.certified6656.dphi.slice (i:=150) (m:=1) (by decide +kernel)).append (Grid.certified8192.dphi.slice (i:=138) (m:=1) (by decide +kernel)))
private def q35xRead11 : Source := ((Grid.aux6656.dphi.slice 151 1).append 1 (Grid.aux8192.dphi.slice 139 1))
private theorem q35xRead11Ok : q35xRead11.Valid 2 Sample.dphi :=
  ((Grid.certified6656.dphi.slice (i:=151) (m:=1) (by decide +kernel)).append (Grid.certified8192.dphi.slice (i:=139) (m:=1) (by decide +kernel)))
private def q35xRead12 : Source := ((Grid.aux9216.phi.slice 86 1).append 1 (Grid.aux11264.phi.slice 182 1))
private theorem q35xRead12Ok : q35xRead12.Valid 2 Sample.phi :=
  ((Grid.certified9216.phi.slice (i:=86) (m:=1) (by decide +kernel)).append (Grid.certified11264.phi.slice (i:=182) (m:=1) (by decide +kernel)))
private def q35xRead13 : Source := ((Grid.aux9216.dphi.slice 86 1).append 1 (Grid.aux11264.dphi.slice 182 1))
private theorem q35xRead13Ok : q35xRead13.Valid 2 Sample.dphi :=
  ((Grid.certified9216.dphi.slice (i:=86) (m:=1) (by decide +kernel)).append (Grid.certified11264.dphi.slice (i:=182) (m:=1) (by decide +kernel)))
private def q35xRead14 : Source := ((Grid.aux9216.dphi.slice 87 1).append 1 (Grid.aux11264.dphi.slice 183 1))
private theorem q35xRead14Ok : q35xRead14.Valid 2 Sample.dphi :=
  ((Grid.certified9216.dphi.slice (i:=87) (m:=1) (by decide +kernel)).append (Grid.certified11264.dphi.slice (i:=183) (m:=1) (by decide +kernel)))
private def q35xRead15 : Source := ((Grid.aux6656.sinc.slice 150 1).append 1 (Grid.aux8192.sinc.slice 138 1))
private theorem q35xRead15Ok : q35xRead15.Valid 2 Sample.sinc :=
  ((Grid.certified6656.sinc.slice (i:=150) (m:=1) (by decide +kernel)).append (Grid.certified8192.sinc.slice (i:=138) (m:=1) (by decide +kernel)))
private def q35xRead16 : Source := ((Grid.aux9216.sinc.slice 87 1).append 1 (Grid.aux11264.sinc.slice 183 1))
private theorem q35xRead16Ok : q35xRead16.Valid 2 Sample.sinc :=
  ((Grid.certified9216.sinc.slice (i:=87) (m:=1) (by decide +kernel)).append (Grid.certified11264.sinc.slice (i:=183) (m:=1) (by decide +kernel)))
private def q35xRead17 : Source := ((Grid.aux6656.th.slice 150 1).append 1 (Grid.aux8192.th.slice 138 1))
private theorem q35xRead17Ok : q35xRead17.Valid 2 Sample.th :=
  ((Grid.certified6656.th.slice (i:=150) (m:=1) (by decide +kernel)).append (Grid.certified8192.th.slice (i:=138) (m:=1) (by decide +kernel)))
private def q35xRead18 : Source := ((Grid.aux9216.th.slice 87 1).append 1 (Grid.aux11264.th.slice 183 1))
private theorem q35xRead18Ok : q35xRead18.Valid 2 Sample.th :=
  ((Grid.certified9216.th.slice (i:=87) (m:=1) (by decide +kernel)).append (Grid.certified11264.th.slice (i:=183) (m:=1) (by decide +kernel)))
def q35xInput : Cubes := ⟨⟨⟨0x040003000000000000000000000000000400027000000000,true⟩,⟨0x04000330000000000000000000000000040002a000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x0400008a3d70a3d600000000000000000400008a3d70a3d6,true⟩⟩,⟨⟨0x0400043cb4aaaaaf00000000000000000400037644aaaaae,true⟩,⟨0x0400052cd7000006000000000000000004000434ba55555a,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040001393edd577700000000000000000400010fe2e29d1c,true⟩⟩⟩
def q35xContract : ContractData := ⟨⟨q35xRead1,q35xRead2⟩,⟨⟨0x0400005310000000000000000000000004000051d0000000,true⟩,⟨q35xRead3,q35xRead4⟩⟩,⟨⟨0x0400004e4000000000000000000000000400004d10000000,true⟩,⟨q35xRead5,q35xRead6⟩⟩,⟨0x040001da12f684c10000000000000000040001da12f684c1,0x040002155555555800000000000000000400021555555558⟩,⟨q35xRead7,q35xRead8⟩,⟨⟨q35xRead9,⟨q35xRead10,q35xRead11⟩⟩,⟨q35xRead12,⟨q35xRead13,q35xRead14⟩⟩⟩,⟨q35xRead15,q35xRead16⟩,⟨q35xRead17,q35xRead18⟩,⟨⟨0x0400011c4b4f1f8c00000000000000000400012ba552c5c6,0x040002f7dda26d87000000000000000004000388e1691669⟩,⟨0x040001054c21611e000000000000000004000100b2dcad49,0x040001956e2990e100000000000000000400018202edde58⟩,⟨0x0400003177949b1b00000000000000000400003cddaafb36,0x0400003c6b111b89000000000000000004000049f22dc2ab⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x0400016604478835000000000000000004000150165ae783,true⟩⟩⟩
theorem q35xContractValid : q35xContract.Valid 2 := ⟨⟨q35xRead1Ok,q35xRead2Ok⟩,⟨q35xRead3Ok,q35xRead4Ok⟩,⟨q35xRead5Ok,q35xRead6Ok⟩,⟨q35xRead7Ok,q35xRead8Ok⟩,⟨⟨q35xRead9Ok,⟨q35xRead10Ok,q35xRead11Ok⟩⟩,⟨q35xRead12Ok,⟨q35xRead13Ok,q35xRead14Ok⟩⟩⟩,⟨q35xRead15Ok,q35xRead16Ok⟩,⟨q35xRead17Ok,q35xRead18Ok⟩⟩
def q35xLeft : Cubes := ⟨⟨⟨0x040003000000000000000000000000000400027000000000,true⟩,⟨0x040003180000000000000000000000000400028800000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x0400008a3d70a3d600000000000000000400008a3d70a3d6,true⟩⟩,⟨⟨0x0400043cb4aaaaaf00000000000000000400037644aaaaae,true⟩,⟨0x0400052cd7000006000000000000000004000434ba55555a,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040001393edd577700000000000000000400010fe2e29d1c,true⟩⟩⟩
def q35xRight : Cubes := ⟨⟨⟨0x040003180000000000000000000000000400028800000000,true⟩,⟨0x04000330000000000000000000000000040002a000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x0400008a3d70a3d600000000000000000400008a3d70a3d6,true⟩⟩,⟨⟨0x0400043cb4aaaaaf00000000000000000400037644aaaaae,true⟩,⟨0x0400052cd7000006000000000000000004000434ba55555a,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040001393edd577700000000000000000400010fe2e29d1c,true⟩⟩⟩
theorem q35xCheck : q35xContract.branchTo 2 .post q35xInput .r ⟨0x0400002e66bdb05700000000000000000400002d487ec95e,true⟩ ⟨0x0400001ffffffffe00000000000000000400001ffffffffe,true⟩ q35xLeft q35xRight = true := by decide +kernel
theorem q35xDone (hl : Solved p13 .post 78 2 q35xLeft) (hr : Solved p13 .post 78 2 q35xRight) : Solved p13 .post 79 2 q35xInput := q35xContractValid.branchTo q35xCheck hl hr
end FreeOrder.FullInfo.Packed.GenPost13
