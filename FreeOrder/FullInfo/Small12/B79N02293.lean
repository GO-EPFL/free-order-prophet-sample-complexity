import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q114xRead1 : Source := ((Grid.page8192.discount.slice 256 1).append 1 (Grid.page9216.discount.slice 0 1))
private theorem q114xRead1Ok : q114xRead1.Valid 2 Sample.v :=
  ((Grid.verified8192.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified9216.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q114xRead2 : Source := ((Grid.page9216.discount.slice 0 1).append 1 (Grid.page9728.discount.slice 256 1))
private theorem q114xRead2Ok : q114xRead2.Valid 2 Sample.v :=
  ((Grid.verified9216.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified9728.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q114xRead3 : Source := (Grid.page512.discount.pull 2 0x174ab)
private theorem q114xRead3Ok : q114xRead3.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x174ab)
private def q114xRead4 : Source := (Grid.page512.discount.pull 2 0x176ac)
private theorem q114xRead4Ok : q114xRead4.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x176ac)
private def q114xRead5 : Source := ((Grid.page1536.discount.slice 309 1).append 1 (Grid.page1024.discount.slice 432 1))
private theorem q114xRead5Ok : q114xRead5.Valid 2 Sample.v :=
  ((Grid.verified1536.1.slice (i:=309) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=432) (m:=1) (by decide +kernel)))
private def q114xRead6 : Source := ((Grid.page1536.discount.slice 310 1).append 1 (Grid.page1024.discount.slice 433 1))
private theorem q114xRead6Ok : q114xRead6.Valid 2 Sample.v :=
  ((Grid.verified1536.1.slice (i:=310) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=433) (m:=1) (by decide +kernel)))
private def q114xRead7 : Source := ((Grid.page7168.discount.slice 212 1).append 1 (Grid.page7680.discount.slice 203 1))
private theorem q114xRead7Ok : q114xRead7.Valid 2 Sample.v :=
  ((Grid.verified7168.1.slice (i:=212) (m:=1) (by decide +kernel)).append (Grid.verified7680.1.slice (i:=203) (m:=1) (by decide +kernel)))
private def q114xRead8 : Source := ((Grid.page8192.discount.slice 341 1).append 1 (Grid.page9216.discount.slice 70 1))
private theorem q114xRead8Ok : q114xRead8.Valid 2 Sample.v :=
  ((Grid.verified8192.1.slice (i:=341) (m:=1) (by decide +kernel)).append (Grid.verified9216.1.slice (i:=70) (m:=1) (by decide +kernel)))
private def q114xRead9 : Source := (Grid.aux512.phi.pull 2 0x174ab)
private theorem q114xRead9Ok : q114xRead9.Valid 2 Sample.phi :=
  (Grid.certified512.phi.short 2 0x174ab (by decide +kernel))
private def q114xRead10 : Source := (Grid.aux512.dphi.pull 2 0x174ab)
private theorem q114xRead10Ok : q114xRead10.Valid 2 Sample.dphi :=
  (Grid.certified512.dphi.short 2 0x174ab (by decide +kernel))
private def q114xRead11 : Source := (Grid.aux512.dphi.pull 2 0x176ac)
private theorem q114xRead11Ok : q114xRead11.Valid 2 Sample.dphi :=
  (Grid.certified512.dphi.short 2 0x176ac (by decide +kernel))
private def q114xRead12 : Source := ((Grid.aux1024.phi.slice 43 1).append 1 (Grid.aux1280.phi.slice 52 1))
private theorem q114xRead12Ok : q114xRead12.Valid 2 Sample.phi :=
  ((Grid.certified1024.phi.slice (i:=43) (m:=1) (by decide +kernel)).append (Grid.certified1280.phi.slice (i:=52) (m:=1) (by decide +kernel)))
private def q114xRead13 : Source := ((Grid.aux1024.dphi.slice 43 1).append 1 (Grid.aux1280.dphi.slice 52 1))
private theorem q114xRead13Ok : q114xRead13.Valid 2 Sample.dphi :=
  ((Grid.certified1024.dphi.slice (i:=43) (m:=1) (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=52) (m:=1) (by decide +kernel)))
private def q114xRead14 : Source := ((Grid.aux1024.dphi.slice 44 1).append 1 (Grid.aux1280.dphi.slice 53 1))
private theorem q114xRead14Ok : q114xRead14.Valid 2 Sample.dphi :=
  ((Grid.certified1024.dphi.slice (i:=44) (m:=1) (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=53) (m:=1) (by decide +kernel)))
private def q114xRead15 : Source := (Grid.aux512.sinc.pull 2 0x174ab)
private theorem q114xRead15Ok : q114xRead15.Valid 2 Sample.sinc :=
  (Grid.certified512.sinc.short 2 0x174ab (by decide +kernel))
private def q114xRead16 : Source := ((Grid.aux1024.sinc.slice 44 1).append 1 (Grid.aux1280.sinc.slice 53 1))
private theorem q114xRead16Ok : q114xRead16.Valid 2 Sample.sinc :=
  ((Grid.certified1024.sinc.slice (i:=44) (m:=1) (by decide +kernel)).append (Grid.certified1280.sinc.slice (i:=53) (m:=1) (by decide +kernel)))
private def q114xRead17 : Source := (Grid.aux512.th.pull 2 0x174ab)
private theorem q114xRead17Ok : q114xRead17.Valid 2 Sample.th :=
  (Grid.certified512.th.short 2 0x174ab (by decide +kernel))
private def q114xRead18 : Source := ((Grid.aux1024.th.slice 44 1).append 1 (Grid.aux1280.th.slice 53 1))
private theorem q114xRead18Ok : q114xRead18.Valid 2 Sample.th :=
  ((Grid.certified1024.th.slice (i:=44) (m:=1) (by decide +kernel)).append (Grid.certified1280.th.slice (i:=53) (m:=1) (by decide +kernel)))
private def q114xRead19 : Source := ((Grid.page8704.discount.slice 128 1).append 1 (Grid.page9216.discount.slice 384 1))
private theorem q114xRead19Ok : q114xRead19.Valid 2 Sample.v :=
  ((Grid.verified8704.1.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified9216.1.slice (i:=384) (m:=1) (by decide +kernel)))
private def q114xRead20 : Source := (Grid.aux768.phi.pull 2 0x1723b)
private theorem q114xRead20Ok : q114xRead20.Valid 2 Sample.phi :=
  (Grid.certified768.phi.short 2 0x1723b (by decide +kernel))
private def q114xRead21 : Source := (Grid.aux768.dphi.pull 2 0x1723b)
private theorem q114xRead21Ok : q114xRead21.Valid 2 Sample.dphi :=
  (Grid.certified768.dphi.short 2 0x1723b (by decide +kernel))
private def q114xRead22 : Source := (Grid.aux768.dphi.pull 2 0x1743c)
private theorem q114xRead22Ok : q114xRead22.Valid 2 Sample.dphi :=
  (Grid.certified768.dphi.short 2 0x1743c (by decide +kernel))
private def q114xRead23 : Source := ((Grid.page8192.price.slice 256 1).append 1 (Grid.page9216.price.slice 0 1))
private theorem q114xRead23Ok : q114xRead23.Valid 2 Sample.U :=
  ((Grid.verified8192.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified9216.2.slice (i:=0) (m:=1) (by decide +kernel)))
private def q114xRead24 : Source := ((Grid.page9216.price.slice 1 1).append 1 (Grid.page9728.price.slice 257 1))
private theorem q114xRead24Ok : q114xRead24.Valid 2 Sample.U :=
  ((Grid.verified9216.2.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified9728.2.slice (i:=257) (m:=1) (by decide +kernel)))
private def q114xRead25 : Source := ((Grid.page8704.price.slice 128 1).append 1 (Grid.page9216.price.slice 384 1))
private theorem q114xRead25Ok : q114xRead25.Valid 2 Sample.U :=
  ((Grid.verified8704.2.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified9216.2.slice (i:=384) (m:=1) (by decide +kernel)))
private def q114xRead26 : Source := ((Grid.page8704.price.slice 129 1).append 1 (Grid.page9216.price.slice 385 1))
private theorem q114xRead26Ok : q114xRead26.Valid 2 Sample.U :=
  ((Grid.verified8704.2.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.verified9216.2.slice (i:=385) (m:=1) (by decide +kernel)))
private def q114xRead27 : Source := (Grid.page512.discount.pull 2 0x35d29)
private theorem q114xRead27Ok : q114xRead27.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x35d29)
private def q114xRead28 : Source := (Grid.page0.discount.pull 2 0x24556)
private theorem q114xRead28Ok : q114xRead28.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x24556)
private def q114xRead29 : Source := (Grid.aux768.psi.pull 2 0x1723b)
private theorem q114xRead29Ok : q114xRead29.Valid 2 Sample.psi :=
  (Grid.certified768.psi.short 2 0x1723b (by decide +kernel))
private def q114xRead30 : Source := (Grid.aux768.psi.pull 2 0x1743c)
private theorem q114xRead30Ok : q114xRead30.Valid 2 Sample.psi :=
  (Grid.certified768.psi.short 2 0x1743c (by decide +kernel))
private def q114xRead31 : Source := (Grid.aux512.psi.pull 2 0x174ab)
private theorem q114xRead31Ok : q114xRead31.Valid 2 Sample.psi :=
  (Grid.certified512.psi.short 2 0x174ab (by decide +kernel))
private def q114xRead32 : Source := ((Grid.aux1024.psi.slice 44 1).append 1 (Grid.aux1280.psi.slice 53 1))
private theorem q114xRead32Ok : q114xRead32.Valid 2 Sample.psi :=
  ((Grid.certified1024.psi.slice (i:=44) (m:=1) (by decide +kernel)).append (Grid.certified1280.psi.slice (i:=53) (m:=1) (by decide +kernel)))
private def q114xRead33 : Source := (Grid.page1024.discount.pull 2 0x2682b)
private theorem q114xRead33Ok : q114xRead33.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x2682b)
private def q114xRead34 : Source := (Grid.page1024.discount.pull 2 0xeea3)
private theorem q114xRead34Ok : q114xRead34.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0xeea3)
private def q114xRead35 : Source := ((Grid.page1536.discount.slice 377 1).append 1 (Grid.page2048.discount.slice 260 1))
private theorem q114xRead35Ok : q114xRead35.Valid 2 Sample.v :=
  ((Grid.verified1536.1.slice (i:=377) (m:=1) (by decide +kernel)).append (Grid.verified2048.1.slice (i:=260) (m:=1) (by decide +kernel)))
def q114xInput : Cubes := ⟨⟨⟨0x040002400000000000000000000000000400021000000000,true⟩,⟨0x040002700000000000000000000000000400024000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae15000000000000000004000063d70a3d70,true⟩⟩,⟨⟨0x0400008429ffffff000000000000000004000080a5ffffff,true⟩,⟨0x040000ad715555550000000000000000040000ab19555555,true⟩⟩,⟨⟨0x04000069460073b5000000000000000004000064a39c7d10,true⟩,⟨0x04000084ff59b617000000000000000004000096978a802f,true⟩⟩⟩
def q114xLeaf : LeafData := ⟨⟨⟨q114xRead1,q114xRead2⟩,⟨⟨0x0400002ba000000000000000000000000400002ab0000000,true⟩,⟨q114xRead3,q114xRead4⟩⟩,⟨⟨0x0400005b0000000000000000000000000400007350000000,true⟩,⟨q114xRead5,q114xRead6⟩⟩,⟨0x04000215555555530000000000000000040002906906906d,0x040003555555555f0000000000000000040003555555555f⟩,⟨q114xRead7,q114xRead8⟩,⟨⟨q114xRead9,⟨q114xRead10,q114xRead11⟩⟩,⟨q114xRead12,⟨q114xRead13,q114xRead14⟩⟩⟩,⟨q114xRead15,q114xRead16⟩,⟨q114xRead17,q114xRead18⟩,⟨⟨0x04000102c735f9c2000000000000000004000104083b6a6f,0x04000105918204680000000000000000040001072a088297⟩,⟨0x040000fc2a762f16000000000000000004000130d8dedec8,0x040001a2ed48bcb300000000000000000400019a904c6841⟩,⟨0x04000179da97c40a00000000000000000400017f07a10d91,0x040001efde5848c60000000000000000040001fd6b58c8e0⟩,⟨0x040000d88079eac00000000000000000040000d92949e88f,true⟩,⟨0x04000094d1aa93f8000000000000000004000093d15279c2,true⟩⟩⟩,⟨⟨q114xRead19,(some ⟨⟨q114xRead20,⟨q114xRead21,q114xRead22⟩⟩,⟨q114xRead10,q114xRead14⟩,⟨⟨q114xRead9,⟨q114xRead10,q114xRead11⟩⟩,⟨q114xRead12,⟨q114xRead13,q114xRead14⟩⟩⟩⟩)⟩,⟨⟨q114xRead23,q114xRead24⟩,⟨q114xRead25,q114xRead26⟩,q114xRead27,q114xRead28,⟨0x0400011882c0ee5100000000000000000400011e294212b3,0x0400011e29422c49000000000000000004000125498c43a5⟩,⟨0x040001763fbd7eb200000000000000000400015e47e06b1d,0x040001763fc4aa8800000000000000000400015e47e6b355⟩,⟨0x0400018ed82337550000000000000000040001763fbe0ce7,0x0400018ed82b5c650000000000000000040001763fc538bc⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000c12d7a55790000000000000000040000cb1186e496,0x040000daba0bbf7f0000000000000000040000db69cbd338,0x040000cfa8df258d0000000000000000040000d4fb734414,0x040000cfa8df258e0000000000000000040000d4fb734415⟩,⟨0x0400009cd322ff8300000000000000000400009138e9f81d,0x040000a7f2e3f09200000000000000000400009cd3232d9d,0x040000a274f7b31a000000000000000004000097129096c7,0x040000a274f7b31b000000000000000004000097129096c8⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000eef00ba0680000000000000000040000ebf369296c,0x040000f4f339f1180000000000000000040000f31f645cf8,0x040000f221607ece0000000000000000040000efc0825a24,0x040000f221607ecf0000000000000000040000efc0825a25⟩⟩,⟨0x040001763fbd7eb200000000000000000400015e47e06b1d,0x0400018ed82b5c650000000000000000040001763fc538bc,0x040001827c57b7a000000000000000000400016a2b60a70a,0x040001827c57b7a100000000000000000400016a2b60a70b⟩,⟨0x04000e00fa484b04000000000000000004000bc4c33e2477,0x0400162aea39b52b0000000000000000040012e13c6caf23,0x0400117525a331a8000000000000000004000ec17a72fba6,0x0400117525a331a9000000000000000004000ec17a72fba7⟩,⟨⟨0x04000215555555530000000000000000040002906906906d,0x040003555555555f0000000000000000040003555555555f,0x040002906906906d0000000000000000040002e6076b9823,0x040002906906906e0000000000000000040002e6076b9824⟩,⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,0x04000e00fa484b04000000000000000004000bc4c33e2477,0x0400162aea39b52b0000000000000000040012e13c6caf23⟩⟩,(some ⟨⟨⟨q114xRead29,q114xRead30⟩,⟨q114xRead10,q114xRead14⟩,⟨⟨q114xRead9,⟨q114xRead10,q114xRead11⟩⟩,⟨q114xRead12,⟨q114xRead13,q114xRead14⟩⟩⟩,⟨q114xRead31,q114xRead32⟩,⟨0x040000d8a03ee13a0000000000000000040000e01560f947,0x040000eace84f3c70000000000000000040000eb3fc8560c⟩⟩,⟨0x0400015eb505f34f00000000000000000400014bee23b88f,0x04000189d6e8f22e00000000000000000400017045f39d37,0x040001730621ed6300000000000000000400015d2898683f,0x040001730621ed6400000000000000000400015d28986840⟩⟩)⟩
theorem q114xLeafValid : q114xLeaf.Valid 2 := ⟨⟨⟨q114xRead1Ok,q114xRead2Ok⟩,⟨q114xRead3Ok,q114xRead4Ok⟩,⟨q114xRead5Ok,q114xRead6Ok⟩,⟨q114xRead7Ok,q114xRead8Ok⟩,⟨⟨q114xRead9Ok,⟨q114xRead10Ok,q114xRead11Ok⟩⟩,⟨q114xRead12Ok,⟨q114xRead13Ok,q114xRead14Ok⟩⟩⟩,⟨q114xRead15Ok,q114xRead16Ok⟩,⟨q114xRead17Ok,q114xRead18Ok⟩⟩,⟨⟨q114xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q114xRead20Ok,⟨q114xRead21Ok,q114xRead22Ok⟩⟩,⟨q114xRead10Ok,q114xRead14Ok⟩,⟨⟨q114xRead9Ok,⟨q114xRead10Ok,q114xRead11Ok⟩⟩,⟨q114xRead12Ok,⟨q114xRead13Ok,q114xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q114xRead23Ok,q114xRead24Ok⟩,⟨q114xRead25Ok,q114xRead26Ok⟩,q114xRead27Ok,q114xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q114xRead29Ok,q114xRead30Ok⟩,⟨q114xRead10Ok,q114xRead14Ok⟩,⟨⟨q114xRead9Ok,⟨q114xRead10Ok,q114xRead11Ok⟩⟩,⟨q114xRead12Ok,⟨q114xRead13Ok,q114xRead14Ok⟩⟩⟩,⟨q114xRead31Ok,q114xRead32Ok⟩⟩)⟩
def q114xPay : BasicRead := ⟨⟨q114xRead3,q114xRead33⟩,⟨q114xRead34,q114xRead35⟩,(.left ⟨0x0400007df8f70b8700000000000000000400008c5d0f0944,0x0400009bb8cdd0080000000000000000040000aa26a05316⟩ ⟨⟨0x040000efef93dcf00000000000000000040000fbcdcdb768,0x04000101a7811f5000000000000000000400010ca005e048⟩,⟨0x040000bc3b102dcb0000000000000000040000aaac77dca2,0x040000d8b2de70130000000000000000040000c7c8656c74⟩⟩ ⟨⟨0x040000f7f9f1880e00000000000000000400010430bcb627,0x0400011f455cd8a900000000000000000400012b16eb6383⟩,⟨0x040000aac791d82f0000000000000000040000983b3e6b36,0x040000d4d05d64f00000000000000000040000c30bdded9a⟩⟩ ⟨⟨0x04000108e008610100000000000000000400010f67edf9af,0x04000148be753e6700000000000000000400014960c35ede⟩,⟨0x04000094ec50a1920000000000000000040000880d15b926,0x040000ccb4f298f30000000000000000040000bcd484091a⟩⟩),⟨0x0400039a1eff6b0500000000000000000400045bae9c2741,0x0400039a1eff6b0600000000000000000400045bae9c2742⟩,⟨0x0400097cdc3c52b30000000000000000040007dd988dd488,0x0400097cdc3c52b40000000000000000040007dd988dd489⟩⟩
theorem q114xPayValid : q114xPay.Valid 2 := ⟨⟨q114xRead3Ok,q114xRead33Ok⟩,⟨q114xRead34Ok,q114xRead35Ok⟩⟩
theorem q114xCheck : q114xLeaf.basic 2 p12 .small q114xInput q114xPay = true := by decide +kernel
theorem q114xDone  : Solved p12 .small 79 2 q114xInput := q114xLeafValid.basic q114xPayValid q114xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
