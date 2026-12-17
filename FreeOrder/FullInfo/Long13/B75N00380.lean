import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.AuxGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q7xRead1 : Source := (Grid.page6656.discount.pull 2 0x20100)
private theorem q7xRead1Ok : q7xRead1.Valid 2 Sample.v :=
  (Grid.verified6656.1.pullFull 2 0x20100)
private def q7xRead2 : Source := (Grid.page7680.discount.pull 2 0x0)
private theorem q7xRead2Ok : q7xRead2.Valid 2 Sample.v :=
  (Grid.verified7680.1.pullFull 2 0x0)
private def q7xRead3 : Source := (Grid.page1024.discount.pull 2 0x170b8)
private theorem q7xRead3Ok : q7xRead3.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x170b8)
private def q7xRead4 : Source := (Grid.page1024.discount.pull 2 0x172b9)
private theorem q7xRead4Ok : q7xRead4.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x172b9)
private def q7xRead5 : Source := (Grid.page512.discount.pull 2 0x349a4)
private theorem q7xRead5Ok : q7xRead5.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x349a4)
private def q7xRead6 : Source := (Grid.page512.discount.pull 2 0x34ba5)
private theorem q7xRead6Ok : q7xRead6.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x34ba5)
private def q7xRead7 : Source := ((Grid.page3584.discount.slice 345 1).append 1 (Grid.page3072.discount.slice 333 1))
private theorem q7xRead7Ok : q7xRead7.Valid 2 Sample.v :=
  ((Grid.verified3584.1.slice (i:=345) (m:=1) (by decide +kernel)).append (Grid.verified3072.1.slice (i:=333) (m:=1) (by decide +kernel)))
private def q7xRead8 : Source := ((Grid.page5632.discount.slice 81 1).append 1 (Grid.page5120.discount.slice 174 1))
private theorem q7xRead8Ok : q7xRead8.Valid 2 Sample.v :=
  ((Grid.verified5632.1.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.verified5120.1.slice (i:=174) (m:=1) (by decide +kernel)))
private def q7xRead9 : Source := ((Grid.aux1792.phi.slice 174 1).append 1 (Grid.aux2304.phi.slice 81 1))
private theorem q7xRead9Ok : q7xRead9.Valid 2 Sample.phi :=
  ((Grid.certified1792.phi.slice (i:=174) (m:=1) (by decide +kernel)).append (Grid.certified2304.phi.slice (i:=81) (m:=1) (by decide +kernel)))
private def q7xRead10 : Source := ((Grid.aux1792.dphi.slice 174 1).append 1 (Grid.aux2304.dphi.slice 81 1))
private theorem q7xRead10Ok : q7xRead10.Valid 2 Sample.dphi :=
  ((Grid.certified1792.dphi.slice (i:=174) (m:=1) (by decide +kernel)).append (Grid.certified2304.dphi.slice (i:=81) (m:=1) (by decide +kernel)))
private def q7xRead11 : Source := ((Grid.aux1792.dphi.slice 175 1).append 1 (Grid.aux2304.dphi.slice 82 1))
private theorem q7xRead11Ok : q7xRead11.Valid 2 Sample.dphi :=
  ((Grid.certified1792.dphi.slice (i:=175) (m:=1) (by decide +kernel)).append (Grid.certified2304.dphi.slice (i:=82) (m:=1) (by decide +kernel)))
private def q7xRead12 : Source := ((Grid.aux2816.phi.slice 166 1).append 1 (Grid.aux3328.phi.slice 178 1))
private theorem q7xRead12Ok : q7xRead12.Valid 2 Sample.phi :=
  ((Grid.certified2816.phi.slice (i:=166) (m:=1) (by decide +kernel)).append (Grid.certified3328.phi.slice (i:=178) (m:=1) (by decide +kernel)))
private def q7xRead13 : Source := ((Grid.aux2816.dphi.slice 166 1).append 1 (Grid.aux3328.dphi.slice 178 1))
private theorem q7xRead13Ok : q7xRead13.Valid 2 Sample.dphi :=
  ((Grid.certified2816.dphi.slice (i:=166) (m:=1) (by decide +kernel)).append (Grid.certified3328.dphi.slice (i:=178) (m:=1) (by decide +kernel)))
private def q7xRead14 : Source := ((Grid.aux2816.dphi.slice 167 1).append 1 (Grid.aux3328.dphi.slice 179 1))
private theorem q7xRead14Ok : q7xRead14.Valid 2 Sample.dphi :=
  ((Grid.certified2816.dphi.slice (i:=167) (m:=1) (by decide +kernel)).append (Grid.certified3328.dphi.slice (i:=179) (m:=1) (by decide +kernel)))
private def q7xRead15 : Source := ((Grid.aux1792.sinc.slice 174 1).append 1 (Grid.aux2304.sinc.slice 81 1))
private theorem q7xRead15Ok : q7xRead15.Valid 2 Sample.sinc :=
  ((Grid.certified1792.sinc.slice (i:=174) (m:=1) (by decide +kernel)).append (Grid.certified2304.sinc.slice (i:=81) (m:=1) (by decide +kernel)))
private def q7xRead16 : Source := ((Grid.aux2816.sinc.slice 167 1).append 1 (Grid.aux3328.sinc.slice 179 1))
private theorem q7xRead16Ok : q7xRead16.Valid 2 Sample.sinc :=
  ((Grid.certified2816.sinc.slice (i:=167) (m:=1) (by decide +kernel)).append (Grid.certified3328.sinc.slice (i:=179) (m:=1) (by decide +kernel)))
private def q7xRead17 : Source := ((Grid.aux1792.th.slice 174 1).append 1 (Grid.aux2304.th.slice 81 1))
private theorem q7xRead17Ok : q7xRead17.Valid 2 Sample.th :=
  ((Grid.certified1792.th.slice (i:=174) (m:=1) (by decide +kernel)).append (Grid.certified2304.th.slice (i:=81) (m:=1) (by decide +kernel)))
private def q7xRead18 : Source := ((Grid.aux2816.th.slice 167 1).append 1 (Grid.aux3328.th.slice 179 1))
private theorem q7xRead18Ok : q7xRead18.Valid 2 Sample.th :=
  ((Grid.certified2816.th.slice (i:=167) (m:=1) (by decide +kernel)).append (Grid.certified3328.th.slice (i:=179) (m:=1) (by decide +kernel)))
private def q7xRead19 : Source := (Grid.page7168.discount.pull 2 0x10080)
private theorem q7xRead19Ok : q7xRead19.Valid 2 Sample.v :=
  (Grid.verified7168.1.pullFull 2 0x10080)
private def q7xRead20 : Source := ((Grid.aux2304.phi.slice 143 1).append 1 (Grid.aux2816.phi.slice 104 1))
private theorem q7xRead20Ok : q7xRead20.Valid 2 Sample.phi :=
  ((Grid.certified2304.phi.slice (i:=143) (m:=1) (by decide +kernel)).append (Grid.certified2816.phi.slice (i:=104) (m:=1) (by decide +kernel)))
private def q7xRead21 : Source := ((Grid.aux2304.dphi.slice 143 1).append 1 (Grid.aux2816.dphi.slice 104 1))
private theorem q7xRead21Ok : q7xRead21.Valid 2 Sample.dphi :=
  ((Grid.certified2304.dphi.slice (i:=143) (m:=1) (by decide +kernel)).append (Grid.certified2816.dphi.slice (i:=104) (m:=1) (by decide +kernel)))
private def q7xRead22 : Source := ((Grid.aux2304.dphi.slice 144 1).append 1 (Grid.aux2816.dphi.slice 105 1))
private theorem q7xRead22Ok : q7xRead22.Valid 2 Sample.dphi :=
  ((Grid.certified2304.dphi.slice (i:=144) (m:=1) (by decide +kernel)).append (Grid.certified2816.dphi.slice (i:=105) (m:=1) (by decide +kernel)))
private def q7xRead23 : Source := (Grid.page6656.price.pull 2 0x20100)
private theorem q7xRead23Ok : q7xRead23.Valid 2 Sample.U :=
  (Grid.verified6656.2.pullFull 2 0x20100)
private def q7xRead24 : Source := (Grid.page7680.price.pull 2 0x201)
private theorem q7xRead24Ok : q7xRead24.Valid 2 Sample.U :=
  (Grid.verified7680.2.pullFull 2 0x201)
private def q7xRead25 : Source := (Grid.page7168.price.pull 2 0x10080)
private theorem q7xRead25Ok : q7xRead25.Valid 2 Sample.U :=
  (Grid.verified7168.2.pullFull 2 0x10080)
private def q7xRead26 : Source := (Grid.page7168.price.pull 2 0x10281)
private theorem q7xRead26Ok : q7xRead26.Valid 2 Sample.U :=
  (Grid.verified7168.2.pullFull 2 0x10281)
private def q7xRead27 : Source := (Grid.page1024.discount.pull 2 0xc462)
private theorem q7xRead27Ok : q7xRead27.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0xc462)
private def q7xRead28 : Source := (Grid.page0.discount.pull 2 0x381c0)
private theorem q7xRead28Ok : q7xRead28.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x381c0)
private def q7xRead29 : Source := ((Grid.aux2304.psi.slice 143 1).append 1 (Grid.aux2816.psi.slice 104 1))
private theorem q7xRead29Ok : q7xRead29.Valid 2 Sample.psi :=
  ((Grid.certified2304.psi.slice (i:=143) (m:=1) (by decide +kernel)).append (Grid.certified2816.psi.slice (i:=104) (m:=1) (by decide +kernel)))
private def q7xRead30 : Source := ((Grid.aux2304.psi.slice 144 1).append 1 (Grid.aux2816.psi.slice 105 1))
private theorem q7xRead30Ok : q7xRead30.Valid 2 Sample.psi :=
  ((Grid.certified2304.psi.slice (i:=144) (m:=1) (by decide +kernel)).append (Grid.certified2816.psi.slice (i:=105) (m:=1) (by decide +kernel)))
private def q7xRead31 : Source := ((Grid.aux1792.psi.slice 174 1).append 1 (Grid.aux2304.psi.slice 81 1))
private theorem q7xRead31Ok : q7xRead31.Valid 2 Sample.psi :=
  ((Grid.certified1792.psi.slice (i:=174) (m:=1) (by decide +kernel)).append (Grid.certified2304.psi.slice (i:=81) (m:=1) (by decide +kernel)))
private def q7xRead32 : Source := ((Grid.aux2816.psi.slice 167 1).append 1 (Grid.aux3328.psi.slice 179 1))
private theorem q7xRead32Ok : q7xRead32.Valid 2 Sample.psi :=
  ((Grid.certified2816.psi.slice (i:=167) (m:=1) (by decide +kernel)).append (Grid.certified3328.psi.slice (i:=179) (m:=1) (by decide +kernel)))
def q7xInput : Cubes := ⟨⟨⟨0x040001b0000000000000000000000000040001b000000000,true⟩,⟨0x040001e0000000000000000000000000040001e000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000999999999900000000000000000400009999999999,true⟩⟩,⟨⟨0x04000136a56aaaab00000000000000000400010000000000,true⟩,⟨0x0400016d4ad55556000000000000000004000136a56aaaab,true⟩⟩,⟨⟨0x04000048b9cd6b7d000000000000000004000048b9cd6b7d,true⟩,⟨0x04000066467232c5000000000000000004000066467232c5,true⟩⟩⟩
def q7xLeaf : LeafData := ⟨⟨⟨q7xRead1,q7xRead2⟩,⟨⟨0x0400004b8000000000000000000000000400004b80000000,true⟩,⟨q7xRead3,q7xRead4⟩⟩,⟨⟨0x0400003a4000000000000000000000000400003a40000000,true⟩,⟨q7xRead5,q7xRead6⟩⟩,⟨0x040001aaaaaaaaac0000000000000000040001aaaaaaaaac,0x040002155555555800000000000000000400021555555558⟩,⟨q7xRead7,q7xRead8⟩,⟨⟨q7xRead9,⟨q7xRead10,q7xRead11⟩⟩,⟨q7xRead12,⟨q7xRead13,q7xRead14⟩⟩⟩,⟨q7xRead15,q7xRead16⟩,⟨q7xRead17,q7xRead18⟩,⟨⟨0x04000114dfa2b56e000000000000000004000110c0b7fc70,0x0400013be77a5dbf00000000000000000400012c09dca57c⟩,⟨0x040000a5087b1b3c0000000000000000040000ad3d3bc3ea,0x040000e854e70cc10000000000000000040000f0068fd422⟩,⟨0x040000b368315c0b0000000000000000040000d2f77ab4ae,0x040000d2f77ab4af00000000000000000400010000000000⟩,⟨0x040000cd1195d1570000000000000000040000c7da4ee402,true⟩,⟨0x040000d5427429150000000000000000040000c586a6a76b,true⟩⟩⟩,⟨⟨q7xRead19,(some ⟨⟨q7xRead20,⟨q7xRead21,q7xRead22⟩⟩,⟨q7xRead10,q7xRead14⟩,⟨⟨q7xRead9,⟨q7xRead10,q7xRead11⟩⟩,⟨q7xRead12,⟨q7xRead13,q7xRead14⟩⟩⟩⟩)⟩,⟨⟨q7xRead23,q7xRead24⟩,⟨q7xRead25,q7xRead26⟩,q7xRead27,q7xRead28,⟨0x0400012e5eb3bd3300000000000000000400012e5eb3bd33,0x0400013a1a6f6c2300000000000000000400013a1a6f6c23⟩,⟨0x0400013142d0bd3200000000000000000400013142d0bd32,0x0400013142d5829700000000000000000400013142d58297⟩,⟨0x04000147346d60eb000000000000000004000147346d60eb,0x040001473472dc390000000000000000040001473472dc39⟩⟩,⟨⟨0x040000b368315c0b0000000000000000040000d2f77ab4ae,0x040000d2f77ab4af00000000000000000400010000000000,0x040000c1e9406aaf0000000000000000040000e74fd8b88f,0x040000c1e9406ab00000000000000000040000e74fd8b890⟩,⟨0x04000089eb6aeeb9000000000000000004000094243cc93a,0x040000a1c5f5e1dd0000000000000000040000acf914c1bc,0x04000095742c92b60000000000000000040000a03ca4b37e,0x04000095742c92b70000000000000000040000a03ca4b37f⟩,⟨0x04000079555bad4b000000000000000004000079555bad4b,0x040000855306ae060000000000000000040000855306ae06,0x0400007f53d076e700000000000000000400007f53d076e7,0x0400007f53d076e800000000000000000400007f53d076e8⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000ca89fa70b50000000000000000040000d11206ef02,0x040000d7d5ccf5f00000000000000000040000ddf60e3e35,0x040000d16e773fd60000000000000000040000d7c732f382,0x040000d16e773fd70000000000000000040000d7c732f383⟩⟩,⟨0x0400013142d0bd3200000000000000000400013142d0bd32,0x040001473472dc390000000000000000040001473472dc39,0x0400013c13d744e600000000000000000400013c13d744e6,0x0400013c13d744e700000000000000000400013c13d744e7⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩⟩,(some ⟨⟨⟨q7xRead29,q7xRead30⟩,⟨q7xRead10,q7xRead14⟩,⟨⟨q7xRead9,⟨q7xRead10,q7xRead11⟩⟩,⟨q7xRead12,⟨q7xRead13,q7xRead14⟩⟩⟩,⟨q7xRead31,q7xRead32⟩,⟨0x040000a1dca307b80000000000000000040000ae042597c0,0x040000bca4540b7d0000000000000000040000c774d8c07a⟩⟩,⟨0x040000fdb8c2ce4f0000000000000000040001051a8348d5,0x0400012b61830a77000000000000000004000130c450a40e,0x04000112aaad6328000000000000000004000119402ac843,0x04000112aaad6329000000000000000004000119402ac844⟩⟩)⟩
theorem q7xLeafValid : q7xLeaf.Valid 2 := ⟨⟨⟨q7xRead1Ok,q7xRead2Ok⟩,⟨q7xRead3Ok,q7xRead4Ok⟩,⟨q7xRead5Ok,q7xRead6Ok⟩,⟨q7xRead7Ok,q7xRead8Ok⟩,⟨⟨q7xRead9Ok,⟨q7xRead10Ok,q7xRead11Ok⟩⟩,⟨q7xRead12Ok,⟨q7xRead13Ok,q7xRead14Ok⟩⟩⟩,⟨q7xRead15Ok,q7xRead16Ok⟩,⟨q7xRead17Ok,q7xRead18Ok⟩⟩,⟨⟨q7xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q7xRead20Ok,⟨q7xRead21Ok,q7xRead22Ok⟩⟩,⟨q7xRead10Ok,q7xRead14Ok⟩,⟨⟨q7xRead9Ok,⟨q7xRead10Ok,q7xRead11Ok⟩⟩,⟨q7xRead12Ok,⟨q7xRead13Ok,q7xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q7xRead23Ok,q7xRead24Ok⟩,⟨q7xRead25Ok,q7xRead26Ok⟩,q7xRead27Ok,q7xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q7xRead29Ok,q7xRead30Ok⟩,⟨q7xRead10Ok,q7xRead14Ok⟩,⟨⟨q7xRead9Ok,⟨q7xRead10Ok,q7xRead11Ok⟩⟩,⟨q7xRead12Ok,⟨q7xRead13Ok,q7xRead14Ok⟩⟩⟩,⟨q7xRead31Ok,q7xRead32Ok⟩⟩)⟩
theorem q7xCheck : Tiny.direct q7xLeaf 2 p13 .long q7xInput = true := by decide +kernel
theorem q7xDone  : Solved p13 .long 75 2 q7xInput := Tiny.direct_sound q7xLeafValid q7xCheck
end FreeOrder.FullInfo.Packed.GenLong13
