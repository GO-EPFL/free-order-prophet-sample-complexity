import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.AuxGrid.Page03
import FreeOrder.FullInfo.AuxGrid.Page04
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
private def q1xRead1 : Source := (((Grid.page6144.discount.slice 0 1).append 1 (Grid.page6656.discount.slice 256 1)).append 2 ((Grid.page6144.discount.slice 0 1).append 1 (Grid.page6656.discount.slice 256 1)))
private theorem q1xRead1Ok : q1xRead1.Valid 4 Sample.v :=
  (((Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified6656.1.slice (i:=256) (m:=1) (by decide +kernel))).append ((Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified6656.1.slice (i:=256) (m:=1) (by decide +kernel))))
private def q1xRead2 : Source := (((Grid.page6656.discount.slice 256 1).append 1 (Grid.page7680.discount.slice 0 1)).append 2 ((Grid.page6656.discount.slice 256 1).append 1 (Grid.page7680.discount.slice 0 1)))
private theorem q1xRead2Ok : q1xRead2.Valid 4 Sample.v :=
  (((Grid.verified6656.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified7680.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified6656.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified7680.1.slice (i:=0) (m:=1) (by decide +kernel))))
private def q1xRead3 : Source := (Grid.page1024.discount.pull 4 0x5c1fd707f)
private theorem q1xRead3Ok : q1xRead3.Valid 4 Sample.v :=
  (Grid.verified1024.1.pullFull 4 0x5c1fd707f)
private def q1xRead4 : Source := (Grid.page1024.discount.pull 4 0x5ca017280)
private theorem q1xRead4Ok : q1xRead4.Valid 4 Sample.v :=
  (Grid.verified1024.1.pullFull 4 0x5ca017280)
private def q1xRead5 : Source := (Grid.page1024.discount.pull 4 0x380e4e039)
private theorem q1xRead5Ok : q1xRead5.Valid 4 Sample.v :=
  (Grid.verified1024.1.pullFull 4 0x380e4e039)
private def q1xRead6 : Source := (Grid.page1024.discount.pull 4 0x388e8e23a)
private theorem q1xRead6Ok : q1xRead6.Valid 4 Sample.v :=
  (Grid.verified1024.1.pullFull 4 0x388e8e23a)
private def q1xRead7 : Source := (((Grid.page2048.discount.slice 467 1).append 1 (Grid.page3072.discount.slice 211 1)).append 2 ((Grid.page1536.discount.slice 507 1).append 1 (Grid.page2560.discount.slice 251 1)))
private theorem q1xRead7Ok : q1xRead7.Valid 4 Sample.v :=
  (((Grid.verified2048.1.slice (i:=467) (m:=1) (by decide +kernel)).append (Grid.verified3072.1.slice (i:=211) (m:=1) (by decide +kernel))).append ((Grid.verified1536.1.slice (i:=507) (m:=1) (by decide +kernel)).append (Grid.verified2560.1.slice (i:=251) (m:=1) (by decide +kernel))))
private def q1xRead8 : Source := (((Grid.page4096.discount.slice 10 1).append 1 (Grid.page4608.discount.slice 266 1)).append 2 ((Grid.page3584.discount.slice 102 1).append 1 (Grid.page4096.discount.slice 358 1)))
private theorem q1xRead8Ok : q1xRead8.Valid 4 Sample.v :=
  (((Grid.verified4096.1.slice (i:=10) (m:=1) (by decide +kernel)).append (Grid.verified4608.1.slice (i:=266) (m:=1) (by decide +kernel))).append ((Grid.verified3584.1.slice (i:=102) (m:=1) (by decide +kernel)).append (Grid.verified4096.1.slice (i:=358) (m:=1) (by decide +kernel))))
private def q1xRead9 : Source := ((Grid.aux2560.phi.pull 2 0x1eaf5).append 2 (Grid.aux3072.phi.pull 2 0x13299))
private theorem q1xRead9Ok : q1xRead9.Valid 4 Sample.phi :=
  ((Grid.certified2560.phi.short 2 0x1eaf5 (by decide +kernel)).append (Grid.certified3072.phi.short 2 0x13299 (by decide +kernel)))
private def q1xRead10 : Source := ((Grid.aux2560.dphi.pull 2 0x1eaf5).append 2 (Grid.aux3072.dphi.pull 2 0x13299))
private theorem q1xRead10Ok : q1xRead10.Valid 4 Sample.dphi :=
  ((Grid.certified2560.dphi.short 2 0x1eaf5 (by decide +kernel)).append (Grid.certified3072.dphi.short 2 0x13299 (by decide +kernel)))
private def q1xRead11 : Source := ((Grid.aux2560.dphi.pull 2 0x1ecf6).append 2 (Grid.aux3072.dphi.pull 2 0x1349a))
private theorem q1xRead11Ok : q1xRead11.Valid 4 Sample.dphi :=
  ((Grid.certified2560.dphi.short 2 0x1ecf6 (by decide +kernel)).append (Grid.certified3072.dphi.short 2 0x1349a (by decide +kernel)))
private def q1xRead12 : Source := ((Grid.aux3584.phi.pull 2 0x582c).append 2 (Grid.aux4096.phi.pull 2 0x804))
private theorem q1xRead12Ok : q1xRead12.Valid 4 Sample.phi :=
  ((Grid.certified3584.phi.short 2 0x582c (by decide +kernel)).append (Grid.certified4096.phi.short 2 0x804 (by decide +kernel)))
private def q1xRead13 : Source := ((Grid.aux3584.dphi.pull 2 0x582c).append 2 (Grid.aux4096.dphi.pull 2 0x804))
private theorem q1xRead13Ok : q1xRead13.Valid 4 Sample.dphi :=
  ((Grid.certified3584.dphi.short 2 0x582c (by decide +kernel)).append (Grid.certified4096.dphi.short 2 0x804 (by decide +kernel)))
private def q1xRead14 : Source := ((Grid.aux3584.dphi.pull 2 0x5a2d).append 2 (Grid.aux4096.dphi.pull 2 0xa05))
private theorem q1xRead14Ok : q1xRead14.Valid 4 Sample.dphi :=
  ((Grid.certified3584.dphi.short 2 0x5a2d (by decide +kernel)).append (Grid.certified4096.dphi.short 2 0xa05 (by decide +kernel)))
private def q1xRead15 : Source := ((Grid.aux2560.sinc.pull 2 0x1eaf5).append 2 (Grid.aux3072.sinc.pull 2 0x13299))
private theorem q1xRead15Ok : q1xRead15.Valid 4 Sample.sinc :=
  ((Grid.certified2560.sinc.short 2 0x1eaf5 (by decide +kernel)).append (Grid.certified3072.sinc.short 2 0x13299 (by decide +kernel)))
private def q1xRead16 : Source := ((Grid.aux3584.sinc.pull 2 0x5a2d).append 2 (Grid.aux4096.sinc.pull 2 0xa05))
private theorem q1xRead16Ok : q1xRead16.Valid 4 Sample.sinc :=
  ((Grid.certified3584.sinc.short 2 0x5a2d (by decide +kernel)).append (Grid.certified4096.sinc.short 2 0xa05 (by decide +kernel)))
private def q1xRead17 : Source := ((Grid.aux2560.th.pull 2 0x1eaf5).append 2 (Grid.aux3072.th.pull 2 0x13299))
private theorem q1xRead17Ok : q1xRead17.Valid 4 Sample.th :=
  ((Grid.certified2560.th.short 2 0x1eaf5 (by decide +kernel)).append (Grid.certified3072.th.short 2 0x13299 (by decide +kernel)))
private def q1xRead18 : Source := ((Grid.aux3584.th.pull 2 0x5a2d).append 2 (Grid.aux4096.th.pull 2 0xa05))
private theorem q1xRead18Ok : q1xRead18.Valid 4 Sample.th :=
  ((Grid.certified3584.th.short 2 0x5a2d (by decide +kernel)).append (Grid.certified4096.th.short 2 0xa05 (by decide +kernel)))
private def q1xRead19 : Source := (((Grid.page6144.discount.slice 384 1).append 1 (Grid.page7168.discount.slice 128 1)).append 2 ((Grid.page6144.discount.slice 384 1).append 1 (Grid.page7168.discount.slice 128 1)))
private theorem q1xRead19Ok : q1xRead19.Valid 4 Sample.v :=
  (((Grid.verified6144.1.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified7168.1.slice (i:=128) (m:=1) (by decide +kernel))).append ((Grid.verified6144.1.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified7168.1.slice (i:=128) (m:=1) (by decide +kernel))))
private def q1xRead20 : Source := (((Grid.page6144.price.slice 0 1).append 1 (Grid.page6656.price.slice 256 1)).append 2 ((Grid.page6144.price.slice 0 1).append 1 (Grid.page6656.price.slice 256 1)))
private theorem q1xRead20Ok : q1xRead20.Valid 4 Sample.U :=
  (((Grid.verified6144.2.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified6656.2.slice (i:=256) (m:=1) (by decide +kernel))).append ((Grid.verified6144.2.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified6656.2.slice (i:=256) (m:=1) (by decide +kernel))))
private def q1xRead21 : Source := (((Grid.page6656.price.slice 257 1).append 1 (Grid.page7680.price.slice 1 1)).append 2 ((Grid.page6656.price.slice 257 1).append 1 (Grid.page7680.price.slice 1 1)))
private theorem q1xRead21Ok : q1xRead21.Valid 4 Sample.U :=
  (((Grid.verified6656.2.slice (i:=257) (m:=1) (by decide +kernel)).append (Grid.verified7680.2.slice (i:=1) (m:=1) (by decide +kernel))).append ((Grid.verified6656.2.slice (i:=257) (m:=1) (by decide +kernel)).append (Grid.verified7680.2.slice (i:=1) (m:=1) (by decide +kernel))))
private def q1xRead22 : Source := (((Grid.page6144.price.slice 384 1).append 1 (Grid.page7168.price.slice 128 1)).append 2 ((Grid.page6144.price.slice 384 1).append 1 (Grid.page7168.price.slice 128 1)))
private theorem q1xRead22Ok : q1xRead22.Valid 4 Sample.U :=
  (((Grid.verified6144.2.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified7168.2.slice (i:=128) (m:=1) (by decide +kernel))).append ((Grid.verified6144.2.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified7168.2.slice (i:=128) (m:=1) (by decide +kernel))))
private def q1xRead23 : Source := (((Grid.page6144.price.slice 385 1).append 1 (Grid.page7168.price.slice 129 1)).append 2 ((Grid.page6144.price.slice 385 1).append 1 (Grid.page7168.price.slice 129 1)))
private theorem q1xRead23Ok : q1xRead23.Valid 4 Sample.U :=
  (((Grid.verified6144.2.slice (i:=385) (m:=1) (by decide +kernel)).append (Grid.verified7168.2.slice (i:=129) (m:=1) (by decide +kernel))).append ((Grid.verified6144.2.slice (i:=385) (m:=1) (by decide +kernel)).append (Grid.verified7168.2.slice (i:=129) (m:=1) (by decide +kernel))))
private def q1xRead24 : Source := (Grid.page512.discount.pull 4 0xf96e7e5b9)
private theorem q1xRead24Ok : q1xRead24.Valid 4 Sample.v :=
  (Grid.verified512.1.pullFull 4 0xf96e7e5b9)
private def q1xRead25 : Source := (Grid.page0.discount.pull 4 0xe06fb9fbe)
private theorem q1xRead25Ok : q1xRead25.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0xe06fb9fbe)
def q1xInput : Cubes := ⟨⟨⟨0x040001b000000000000000000000000004000180000000000000000000000000040001b00000000000000000000000000400018000000000,true⟩,⟨0x040001e0000000000000000000000000040001b0000000000000000000000000040001e0000000000000000000000000040001b000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x0400008a3d70a3d600000000000000000400008a3d70a3d600000000000000000400008a3d70a3d600000000000000000400008a3d70a3d6,true⟩⟩,⟨⟨0x040001a3f04000010000000000000000040001a3f040000100000000000000000400016d4ad5555600000000000000000400016d4ad55556,true⟩,⟨0x040001da95aaaaac0000000000000000040001da95aaaaac0000000000000000040001a3f04000010000000000000000040001a3f0400001,true⟩⟩,⟨⟨0x04000048b9cd6b7d000000000000000004000048b9cd6b7d000000000000000004000048b9cd6b7d000000000000000004000048b9cd6b7d,true⟩,⟨0x04000066467232c5000000000000000004000066467232c5000000000000000004000066467232c5000000000000000004000066467232c5,true⟩⟩⟩
def q1xLeaf : LeafData := ⟨⟨⟨q1xRead1,q1xRead2⟩,⟨⟨0x0400004b80000000000000000000000004000047f000000000000000000000000400004b80000000000000000000000004000047f0000000,true⟩,⟨q1xRead3,q1xRead4⟩⟩,⟨⟨0x0400004700000000000000000000000004000043900000000000000000000000040000470000000000000000000000000400004390000000,true⟩,⟨q1xRead5,q1xRead6⟩⟩,⟨0x040001da12f684c10000000000000000040001da12f684c10000000000000000040001da12f684c10000000000000000040001da12f684c1,0x0400021555555558000000000000000004000215555555580000000000000000040002155555555800000000000000000400021555555558⟩,⟨q1xRead7,q1xRead8⟩,⟨⟨q1xRead9,⟨q1xRead10,q1xRead11⟩⟩,⟨q1xRead12,⟨q1xRead13,q1xRead14⟩⟩⟩,⟨q1xRead15,q1xRead16⟩,⟨q1xRead17,q1xRead18⟩,⟨⟨0x04000120cd82f979000000000000000004000132aebe84ae00000000000000000400011a1adeb453000000000000000004000127d49b3dfa,0x04000156e17a37750000000000000000040001957eb133890000000000000000040001407c89d0a8000000000000000004000169f91dd879⟩,⟨0x040000abe3b72a2e00000000000000000400009aa21a99710000000000000000040000b520fcc4ac0000000000000000040000a59d6a7bbf,0x040000d96f9310140000000000000000040000c6c7dc07ae0000000000000000040000e253a7a2660000000000000000040000d20da0e7db⟩,⟨0x0400008a175e284c00000000000000000400008a175e284c00000000000000000400009c0f9acb7100000000000000000400009c0f9acb71,0x0400009c0f9acb7200000000000000000400009c0f9acb720000000000000000040000b368315c0c0000000000000000040000b368315c0c⟩,⟨0x040000d5a52e66340000000000000000040000e855b85d780000000000000000040000ce8cf5a40f0000000000000000040000db83458e5f,true⟩,⟨0x040000f06625eaff0000000000000000040000f06625eaff0000000000000000040000e379f309610000000000000000040000e379f30961,true⟩⟩⟩,⟨⟨q1xRead19,none⟩,⟨⟨q1xRead20,q1xRead21⟩,⟨q1xRead22,q1xRead23⟩,q1xRead24,q1xRead25,⟨0x0400012e5eb3bd3300000000000000000400013a1a6f42ed00000000000000000400012e5eb3bd3300000000000000000400013a1a6f42ed,0x0400013a1a6f6c23000000000000000004000149870c634600000000000000000400013a1a6f6c23000000000000000004000149870c6346⟩,⟨0x0400013142d0bd3200000000000000000400011ca9482b1600000000000000000400013142d0bd3200000000000000000400011ca9482b16,0x0400013142d5829700000000000000000400011ca94c513200000000000000000400013142d5829700000000000000000400011ca94c5132⟩,⟨0x04000147346d60eb00000000000000000400013142d125cb000000000000000004000147346d60eb00000000000000000400013142d125cb,0x040001473472dc3900000000000000000400013142d5eb2f0000000000000000040001473472dc3900000000000000000400013142d5eb2f⟩⟩,⟨⟨0x0400008a175e284c00000000000000000400008a175e284c00000000000000000400009c0f9acb7100000000000000000400009c0f9acb71,0x0400009c0f9acb7200000000000000000400009c0f9acb720000000000000000040000b368315c0c0000000000000000040000b368315c0c,0x0400009286f9007300000000000000000400009286f900730000000000000000040000a6ebef99da0000000000000000040000a6ebef99da,0x0400009286f9007400000000000000000400009286f900740000000000000000040000a6ebef99db0000000000000000040000a6ebef99db⟩,⟨0x0400007fee5d4fa300000000000000000400007fee5d4fa3000000000000000004000087c037a78f000000000000000004000087c037a78f,0x0400008f39dcdc6100000000000000000400008f39dcdc61000000000000000004000097ef8b33d0000000000000000004000097ef8b33d0,0x0400008760441b7b00000000000000000400008760441b7b00000000000000000400008fa548204b00000000000000000400008fa548204b,0x0400008760441b7c00000000000000000400008760441b7c00000000000000000400008fa548204c00000000000000000400008fa548204c⟩,⟨0x04000079555bad4b00000000000000000400006d756f6a40000000000000000004000079555bad4b00000000000000000400006d756f6a40,0x040000855306ae06000000000000000004000079555bd2300000000000000000040000855306ae06000000000000000004000079555bd230,0x0400007f53d076e70000000000000000040000735e5f01da00000000000000000400007f53d076e70000000000000000040000735e5f01da,0x0400007f53d076e80000000000000000040000735e5f01db00000000000000000400007f53d076e80000000000000000040000735e5f01db⟩,⟨0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000⟩,⟨0x040000bea0dcd8720000000000000000040000b51774dad40000000000000000040000c4673c4c640000000000000000040000bb67e55f6d,0x040000cc8b67276e0000000000000000040000c4673c66d30000000000000000040000d209c953ee0000000000000000040000ca89fa8929,0x040000c5cbcbd8b80000000000000000040000bcefe814530000000000000000040000cb7293cbe50000000000000000040000c32f305795,0x040000c5cbcbd8b90000000000000000040000bcefe814540000000000000000040000cb7293cbe60000000000000000040000c32f305796⟩⟩,⟨0x0400013142d0bd3200000000000000000400011ca9482b1600000000000000000400013142d0bd3200000000000000000400011ca9482b16,0x040001473472dc3900000000000000000400013142d5eb2f0000000000000000040001473472dc3900000000000000000400013142d5eb2f,0x0400013c13d744e6000000000000000004000126c7f07cc400000000000000000400013c13d744e6000000000000000004000126c7f07cc4,0x0400013c13d744e7000000000000000004000126c7f07cc500000000000000000400013c13d744e7000000000000000004000126c7f07cc5⟩,⟨0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000⟩,⟨⟨0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000⟩,⟨0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000⟩,0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000⟩⟩,none⟩
theorem q1xLeafValid : q1xLeaf.Valid 4 := ⟨⟨⟨q1xRead1Ok,q1xRead2Ok⟩,⟨q1xRead3Ok,q1xRead4Ok⟩,⟨q1xRead5Ok,q1xRead6Ok⟩,⟨q1xRead7Ok,q1xRead8Ok⟩,⟨⟨q1xRead9Ok,⟨q1xRead10Ok,q1xRead11Ok⟩⟩,⟨q1xRead12Ok,⟨q1xRead13Ok,q1xRead14Ok⟩⟩⟩,⟨q1xRead15Ok,q1xRead16Ok⟩,⟨q1xRead17Ok,q1xRead18Ok⟩⟩,⟨⟨q1xRead19Ok,(by intro t ht; cases ht)⟩,⟨⟨q1xRead20Ok,q1xRead21Ok⟩,⟨q1xRead22Ok,q1xRead23Ok⟩,q1xRead24Ok,q1xRead25Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q1xCheck : Tiny.direct q1xLeaf 4 p13 .long q1xInput = true := by decide +kernel
theorem q1xDone  : Solved p13 .long 74 4 q1xInput := Tiny.direct_sound q1xLeafValid q1xCheck
end FreeOrder.FullInfo.Packed.GenLong13
