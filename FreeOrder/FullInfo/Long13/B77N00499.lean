import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.AuxGrid.Page03
import FreeOrder.FullInfo.AuxGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q60xRead1 : Source := (Grid.page8192.discount.pull 2 0x20100)
private theorem q60xRead1Ok : q60xRead1.Valid 2 Sample.v :=
  (Grid.verified8192.1.pullFull 2 0x20100)
private def q60xRead2 : Source := (Grid.page9216.discount.pull 2 0x0)
private theorem q60xRead2Ok : q60xRead2.Valid 2 Sample.v :=
  (Grid.verified9216.1.pullFull 2 0x0)
private def q60xRead3 : Source := (Grid.page1024.discount.pull 2 0x1f8fc)
private theorem q60xRead3Ok : q60xRead3.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x1f8fc)
private def q60xRead4 : Source := (Grid.page1024.discount.pull 2 0x1fafd)
private theorem q60xRead4Ok : q60xRead4.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x1fafd)
private def q60xRead5 : Source := ((Grid.page512.discount.slice 479 1).append 1 (Grid.page1024.discount.slice 177 1))
private theorem q60xRead5Ok : q60xRead5.Valid 2 Sample.v :=
  ((Grid.verified512.1.slice (i:=479) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=177) (m:=1) (by decide +kernel)))
private def q60xRead6 : Source := ((Grid.page512.discount.slice 480 1).append 1 (Grid.page1024.discount.slice 178 1))
private theorem q60xRead6Ok : q60xRead6.Valid 2 Sample.v :=
  ((Grid.verified512.1.slice (i:=480) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=178) (m:=1) (by decide +kernel)))
private def q60xRead7 : Source := ((Grid.page4608.discount.slice 333 1).append 1 (Grid.page4096.discount.slice 251 1))
private theorem q60xRead7Ok : q60xRead7.Valid 2 Sample.v :=
  ((Grid.verified4608.1.slice (i:=333) (m:=1) (by decide +kernel)).append (Grid.verified4096.1.slice (i:=251) (m:=1) (by decide +kernel)))
private def q60xRead8 : Source := ((Grid.page6656.discount.slice 174 1).append 1 (Grid.page6144.discount.slice 266 1))
private theorem q60xRead8Ok : q60xRead8.Valid 2 Sample.v :=
  ((Grid.verified6656.1.slice (i:=174) (m:=1) (by decide +kernel)).append (Grid.verified6144.1.slice (i:=266) (m:=1) (by decide +kernel)))
private def q60xRead9 : Source := ((Grid.aux2304.phi.slice 81 1).append 1 (Grid.aux2560.phi.slice 245 1))
private theorem q60xRead9Ok : q60xRead9.Valid 2 Sample.phi :=
  ((Grid.certified2304.phi.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.certified2560.phi.slice (i:=245) (m:=1) (by decide +kernel)))
private def q60xRead10 : Source := ((Grid.aux2304.dphi.slice 81 1).append 1 (Grid.aux2560.dphi.slice 245 1))
private theorem q60xRead10Ok : q60xRead10.Valid 2 Sample.dphi :=
  ((Grid.certified2304.dphi.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.certified2560.dphi.slice (i:=245) (m:=1) (by decide +kernel)))
private def q60xRead11 : Source := ((Grid.aux2304.dphi.slice 82 1).append 1 (Grid.aux2560.dphi.slice 246 1))
private theorem q60xRead11Ok : q60xRead11.Valid 2 Sample.dphi :=
  ((Grid.certified2304.dphi.slice (i:=82) (m:=1) (by decide +kernel)).append (Grid.certified2560.dphi.slice (i:=246) (m:=1) (by decide +kernel)))
private def q60xRead12 : Source := ((Grid.aux3328.phi.slice 178 1).append 1 (Grid.aux4096.phi.slice 4 1))
private theorem q60xRead12Ok : q60xRead12.Valid 2 Sample.phi :=
  ((Grid.certified3328.phi.slice (i:=178) (m:=1) (by decide +kernel)).append (Grid.certified4096.phi.slice (i:=4) (m:=1) (by decide +kernel)))
private def q60xRead13 : Source := ((Grid.aux3328.dphi.slice 178 1).append 1 (Grid.aux4096.dphi.slice 4 1))
private theorem q60xRead13Ok : q60xRead13.Valid 2 Sample.dphi :=
  ((Grid.certified3328.dphi.slice (i:=178) (m:=1) (by decide +kernel)).append (Grid.certified4096.dphi.slice (i:=4) (m:=1) (by decide +kernel)))
private def q60xRead14 : Source := ((Grid.aux3328.dphi.slice 179 1).append 1 (Grid.aux4096.dphi.slice 5 1))
private theorem q60xRead14Ok : q60xRead14.Valid 2 Sample.dphi :=
  ((Grid.certified3328.dphi.slice (i:=179) (m:=1) (by decide +kernel)).append (Grid.certified4096.dphi.slice (i:=5) (m:=1) (by decide +kernel)))
private def q60xRead15 : Source := ((Grid.aux2304.sinc.slice 81 1).append 1 (Grid.aux2560.sinc.slice 245 1))
private theorem q60xRead15Ok : q60xRead15.Valid 2 Sample.sinc :=
  ((Grid.certified2304.sinc.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.certified2560.sinc.slice (i:=245) (m:=1) (by decide +kernel)))
private def q60xRead16 : Source := ((Grid.aux3328.sinc.slice 179 1).append 1 (Grid.aux4096.sinc.slice 5 1))
private theorem q60xRead16Ok : q60xRead16.Valid 2 Sample.sinc :=
  ((Grid.certified3328.sinc.slice (i:=179) (m:=1) (by decide +kernel)).append (Grid.certified4096.sinc.slice (i:=5) (m:=1) (by decide +kernel)))
private def q60xRead17 : Source := ((Grid.aux2304.th.slice 81 1).append 1 (Grid.aux2560.th.slice 245 1))
private theorem q60xRead17Ok : q60xRead17.Valid 2 Sample.th :=
  ((Grid.certified2304.th.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.certified2560.th.slice (i:=245) (m:=1) (by decide +kernel)))
private def q60xRead18 : Source := ((Grid.aux3328.th.slice 179 1).append 1 (Grid.aux4096.th.slice 5 1))
private theorem q60xRead18Ok : q60xRead18.Valid 2 Sample.th :=
  ((Grid.certified3328.th.slice (i:=179) (m:=1) (by decide +kernel)).append (Grid.certified4096.th.slice (i:=5) (m:=1) (by decide +kernel)))
private def q60xRead19 : Source := (Grid.page8704.discount.pull 2 0x10080)
private theorem q60xRead19Ok : q60xRead19.Valid 2 Sample.v :=
  (Grid.verified8704.1.pullFull 2 0x10080)
private def q60xRead20 : Source := ((Grid.aux2816.phi.slice 104 1).append 1 (Grid.aux3328.phi.slice 98 1))
private theorem q60xRead20Ok : q60xRead20.Valid 2 Sample.phi :=
  ((Grid.certified2816.phi.slice (i:=104) (m:=1) (by decide +kernel)).append (Grid.certified3328.phi.slice (i:=98) (m:=1) (by decide +kernel)))
private def q60xRead21 : Source := ((Grid.aux2816.dphi.slice 104 1).append 1 (Grid.aux3328.dphi.slice 98 1))
private theorem q60xRead21Ok : q60xRead21.Valid 2 Sample.dphi :=
  ((Grid.certified2816.dphi.slice (i:=104) (m:=1) (by decide +kernel)).append (Grid.certified3328.dphi.slice (i:=98) (m:=1) (by decide +kernel)))
private def q60xRead22 : Source := ((Grid.aux2816.dphi.slice 105 1).append 1 (Grid.aux3328.dphi.slice 99 1))
private theorem q60xRead22Ok : q60xRead22.Valid 2 Sample.dphi :=
  ((Grid.certified2816.dphi.slice (i:=105) (m:=1) (by decide +kernel)).append (Grid.certified3328.dphi.slice (i:=99) (m:=1) (by decide +kernel)))
private def q60xRead23 : Source := (Grid.page8192.price.pull 2 0x20100)
private theorem q60xRead23Ok : q60xRead23.Valid 2 Sample.U :=
  (Grid.verified8192.2.pullFull 2 0x20100)
private def q60xRead24 : Source := (Grid.page9216.price.pull 2 0x201)
private theorem q60xRead24Ok : q60xRead24.Valid 2 Sample.U :=
  (Grid.verified9216.2.pullFull 2 0x201)
private def q60xRead25 : Source := (Grid.page8704.price.pull 2 0x10080)
private theorem q60xRead25Ok : q60xRead25.Valid 2 Sample.U :=
  (Grid.verified8704.2.pullFull 2 0x10080)
private def q60xRead26 : Source := (Grid.page8704.price.pull 2 0x10281)
private theorem q60xRead26Ok : q60xRead26.Valid 2 Sample.U :=
  (Grid.verified8704.2.pullFull 2 0x10281)
private def q60xRead27 : Source := ((Grid.page1536.discount.slice 124 1).append 1 (Grid.page1024.discount.slice 470 1))
private theorem q60xRead27Ok : q60xRead27.Valid 2 Sample.v :=
  ((Grid.verified1536.1.slice (i:=124) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=470) (m:=1) (by decide +kernel)))
private def q60xRead28 : Source := (Grid.page512.discount.pull 2 0x8025)
private theorem q60xRead28Ok : q60xRead28.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x8025)
private def q60xRead29 : Source := ((Grid.aux2816.psi.slice 104 1).append 1 (Grid.aux3328.psi.slice 98 1))
private theorem q60xRead29Ok : q60xRead29.Valid 2 Sample.psi :=
  ((Grid.certified2816.psi.slice (i:=104) (m:=1) (by decide +kernel)).append (Grid.certified3328.psi.slice (i:=98) (m:=1) (by decide +kernel)))
private def q60xRead30 : Source := ((Grid.aux2816.psi.slice 105 1).append 1 (Grid.aux3328.psi.slice 99 1))
private theorem q60xRead30Ok : q60xRead30.Valid 2 Sample.psi :=
  ((Grid.certified2816.psi.slice (i:=105) (m:=1) (by decide +kernel)).append (Grid.certified3328.psi.slice (i:=99) (m:=1) (by decide +kernel)))
private def q60xRead31 : Source := ((Grid.aux2304.psi.slice 81 1).append 1 (Grid.aux2560.psi.slice 245 1))
private theorem q60xRead31Ok : q60xRead31.Valid 2 Sample.psi :=
  ((Grid.certified2304.psi.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.certified2560.psi.slice (i:=245) (m:=1) (by decide +kernel)))
private def q60xRead32 : Source := ((Grid.aux3328.psi.slice 179 1).append 1 (Grid.aux4096.psi.slice 5 1))
private theorem q60xRead32Ok : q60xRead32.Valid 2 Sample.psi :=
  ((Grid.certified3328.psi.slice (i:=179) (m:=1) (by decide +kernel)).append (Grid.certified4096.psi.slice (i:=5) (m:=1) (by decide +kernel)))
def q60xInput : Cubes := ⟨⟨⟨0x040002100000000000000000000000000400021000000000,true⟩,⟨0x040002400000000000000000000000000400024000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x0400008a3d70a3d600000000000000000400009999999999,true⟩⟩,⟨⟨0x0400016d4ad55556000000000000000004000136a56aaaab,true⟩,⟨0x040001da95aaaaac00000000000000000400016d4ad55556,true⟩⟩,⟨⟨0x04000049db799f1d000000000000000004000050ac0752fe,true⟩,⟨0x04000083d316fa0e000000000000000004000083d316fa0e,true⟩⟩⟩
def q60xLeaf : LeafData := ⟨⟨⟨q60xRead1,q60xRead2⟩,⟨⟨0x0400004fc000000000000000000000000400004fc0000000,true⟩,⟨q60xRead3,q60xRead4⟩⟩,⟨⟨0x0400004b1000000000000000000000000400003df0000000,true⟩,⟨q60xRead5,q60xRead6⟩⟩,⟨0x040001da12f684c10000000000000000040001aaaaaaaaac,0x040002155555555800000000000000000400021555555558⟩,⟨q60xRead7,q60xRead8⟩,⟨⟨q60xRead9,⟨q60xRead10,q60xRead11⟩⟩,⟨q60xRead12,⟨q60xRead13,q60xRead14⟩⟩⟩,⟨q60xRead15,q60xRead16⟩,⟨q60xRead17,q60xRead18⟩,⟨⟨0x0400010bb396d7c8000000000000000004000109740a4243,0x04000122ce8b46f60000000000000000040001192fdeb709⟩,⟨0x040000c72799eeb10000000000000000040000bb089fa123,0x040000f96a76f3f30000000000000000040000ff8a4c1cb8⟩,⟨0x0400008a175e284c0000000000000000040000b368315c0b,0x040000b368315c0c0000000000000000040000d2f77ab4af⟩,⟨0x040000c4c111336f0000000000000000040000c178f675c9,true⟩,⟨0x040000f1d311d3dd0000000000000000040000d542742915,true⟩⟩⟩,⟨⟨q60xRead19,(some ⟨⟨q60xRead20,⟨q60xRead21,q60xRead22⟩⟩,⟨q60xRead10,q60xRead14⟩,⟨⟨q60xRead9,⟨q60xRead10,q60xRead11⟩⟩,⟨q60xRead12,⟨q60xRead13,q60xRead14⟩⟩⟩⟩)⟩,⟨⟨q60xRead23,q60xRead24⟩,⟨q60xRead25,q60xRead26⟩,q60xRead27,q60xRead28,⟨0x0400011e294212b300000000000000000400011e294212b3,0x04000125498c43a5000000000000000004000125498c43a5⟩,⟨0x0400015e47e06b1d00000000000000000400015e47e06b1d,0x0400015e47e6b35500000000000000000400015e47e6b355⟩,⟨0x040001763fbe0ce70000000000000000040001763fbe0ce7,0x040001763fc538bc0000000000000000040001763fc538bc⟩⟩,⟨⟨0x0400008a175e284c0000000000000000040000b368315c0b,0x040000b368315c0c0000000000000000040000d2f77ab4af,0x0400009c0f9acb710000000000000000040000c1e9406aaf,0x0400009c0f9acb720000000000000000040000c1e9406ab0⟩,⟨0x0400007fee5d4fa3000000000000000004000089eb6aeeb9,0x04000097ef8b33d00000000000000000040000a1c5f5e1dd,0x0400008b6366ebb5000000000000000004000095742c92b6,0x0400008b6366ebb6000000000000000004000095742c92b7⟩,⟨0x0400009138e9f81d00000000000000000400009138e9f81d,0x0400009cd3232d9d00000000000000000400009cd3232d9d,0x04000097129096c7000000000000000004000097129096c7,0x04000097129096c8000000000000000004000097129096c8⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000cf2bf377ff0000000000000000040000d8b08f89be,0x040000de882e1a580000000000000000040000e2f88cbe33,0x040000d7257034040000000000000000040000de104221e0,0x040000d7257034050000000000000000040000de104221e1⟩⟩,⟨0x0400015e47e06b1d00000000000000000400015e47e06b1d,0x040001763fc538bc0000000000000000040001763fc538bc,0x0400016a2b60a70a00000000000000000400016a2b60a70a,0x0400016a2b60a70b00000000000000000400016a2b60a70b⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩⟩,(some ⟨⟨⟨q60xRead29,q60xRead30⟩,⟨q60xRead10,q60xRead14⟩,⟨⟨q60xRead9,⟨q60xRead10,q60xRead11⟩⟩,⟨q60xRead12,⟨q60xRead13,q60xRead14⟩⟩⟩,⟨q60xRead31,q60xRead32⟩,⟨0x04000094e486896b0000000000000000040000a1dca307b8,0x040000b242a639d90000000000000000040000bca4540b7d⟩⟩,⟨0x0400011a63439e640000000000000000040001243a23100b,0x0400015203e0b20400000000000000000400015776fb8193,0x04000133b523f31200000000000000000400013bc7f10096,0x04000133b523f31300000000000000000400013bc7f10097⟩⟩)⟩
theorem q60xLeafValid : q60xLeaf.Valid 2 := ⟨⟨⟨q60xRead1Ok,q60xRead2Ok⟩,⟨q60xRead3Ok,q60xRead4Ok⟩,⟨q60xRead5Ok,q60xRead6Ok⟩,⟨q60xRead7Ok,q60xRead8Ok⟩,⟨⟨q60xRead9Ok,⟨q60xRead10Ok,q60xRead11Ok⟩⟩,⟨q60xRead12Ok,⟨q60xRead13Ok,q60xRead14Ok⟩⟩⟩,⟨q60xRead15Ok,q60xRead16Ok⟩,⟨q60xRead17Ok,q60xRead18Ok⟩⟩,⟨⟨q60xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q60xRead20Ok,⟨q60xRead21Ok,q60xRead22Ok⟩⟩,⟨q60xRead10Ok,q60xRead14Ok⟩,⟨⟨q60xRead9Ok,⟨q60xRead10Ok,q60xRead11Ok⟩⟩,⟨q60xRead12Ok,⟨q60xRead13Ok,q60xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q60xRead23Ok,q60xRead24Ok⟩,⟨q60xRead25Ok,q60xRead26Ok⟩,q60xRead27Ok,q60xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q60xRead29Ok,q60xRead30Ok⟩,⟨q60xRead10Ok,q60xRead14Ok⟩,⟨⟨q60xRead9Ok,⟨q60xRead10Ok,q60xRead11Ok⟩⟩,⟨q60xRead12Ok,⟨q60xRead13Ok,q60xRead14Ok⟩⟩⟩,⟨q60xRead31Ok,q60xRead32Ok⟩⟩)⟩
theorem q60xCheck : Tiny.direct q60xLeaf 2 p13 .long q60xInput = true := by decide +kernel
theorem q60xDone  : Solved p13 .long 77 2 q60xInput := Tiny.direct_sound q60xLeafValid q60xCheck
end FreeOrder.FullInfo.Packed.GenLong13
