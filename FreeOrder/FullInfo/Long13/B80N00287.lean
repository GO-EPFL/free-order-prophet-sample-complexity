import FreeOrder.FullInfo.AuxGrid.Page04
import FreeOrder.FullInfo.AuxGrid.Page05
import FreeOrder.FullInfo.AuxGrid.Page06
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
private def q198xRead1 : Source := (((Grid.page5120.discount.pull 2 0x20100).append 2 (Grid.page6144.discount.slice 0 1)).append 3 (Grid.page6656.discount.slice 256 1))
private theorem q198xRead1Ok : q198xRead1.Valid 4 Sample.v :=
  (((Grid.verified5120.1.pullFull 2 0x20100).append (Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified6656.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q198xRead2 : Source := (((Grid.page6144.discount.pull 2 0x0).append 2 (Grid.page6656.discount.slice 256 1)).append 3 (Grid.page7680.discount.slice 0 1))
private theorem q198xRead2Ok : q198xRead2.Valid 4 Sample.v :=
  (((Grid.verified6144.1.pullFull 2 0x0).append (Grid.verified6656.1.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified7680.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q198xRead3 : Source := ((Grid.page1024.discount.pull 3 0x1ffffff).append 3 (Grid.page1536.discount.slice 172 1))
private theorem q198xRead3Ok : q198xRead3.Valid 4 Sample.v :=
  ((Grid.verified1024.1.pullFull 3 0x1ffffff).append (Grid.verified1536.1.slice (i:=172) (m:=1) (by decide +kernel)))
private def q198xRead4 : Source := (((Grid.page1536.discount.pull 2 0x0).append 2 (Grid.page1024.discount.slice 128 1)).append 3 (Grid.page1536.discount.slice 173 1))
private theorem q198xRead4Ok : q198xRead4.Valid 4 Sample.v :=
  (((Grid.verified1536.1.pullFull 2 0x0).append (Grid.verified1024.1.slice (i:=128) (m:=1) (by decide +kernel))).append (Grid.verified1536.1.slice (i:=173) (m:=1) (by decide +kernel)))
private def q198xRead5 : Source := ((Grid.page0.discount.pull 2 0x3b9dc).append 2 (Grid.page512.discount.pull 2 0x8372))
private theorem q198xRead5Ok : q198xRead5.Valid 4 Sample.v :=
  ((Grid.verified0.1.pullFull 2 0x3b9dc).append (Grid.verified512.1.pullFull 2 0x8372))
private def q198xRead6 : Source := ((Grid.page0.discount.pull 2 0x3bbdd).append 2 (Grid.page512.discount.pull 2 0x8573))
private theorem q198xRead6Ok : q198xRead6.Valid 4 Sample.v :=
  ((Grid.verified0.1.pullFull 2 0x3bbdd).append (Grid.verified512.1.pullFull 2 0x8573))
private def q198xRead7 : Source := (Grid.page0.discount.pull 4 0x1c80000)
private theorem q198xRead7Ok : q198xRead7.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x1c80000)
private def q198xRead8 : Source := (((Grid.page1024.discount.pull 2 0x25128).append 2 (Grid.page1536.discount.slice 52 1)).append 3 (Grid.page1024.discount.slice 1 1))
private theorem q198xRead8Ok : q198xRead8.Valid 4 Sample.v :=
  (((Grid.verified1024.1.pullFull 2 0x25128).append (Grid.verified1536.1.slice (i:=52) (m:=1) (by decide +kernel))).append (Grid.verified1024.1.slice (i:=1) (m:=1) (by decide +kernel)))
private def q198xRead9 : Source := (((Grid.aux4608.phi.pull 2 0x1aed7).append 2 (Grid.aux5120.phi.slice 203 1)).append 3 (Grid.aux6400.phi.slice 254 1))
private theorem q198xRead9Ok : q198xRead9.Valid 4 Sample.phi :=
  (((Grid.certified4608.phi.short 2 0x1aed7 (by decide +kernel)).append (Grid.certified5120.phi.slice (i:=203) (m:=1) (by decide +kernel))).append (Grid.certified6400.phi.slice (i:=254) (m:=1) (by decide +kernel)))
private def q198xRead10 : Source := (((Grid.aux4608.dphi.pull 2 0x1aed7).append 2 (Grid.aux5120.dphi.slice 203 1)).append 3 (Grid.aux6400.dphi.slice 254 1))
private theorem q198xRead10Ok : q198xRead10.Valid 4 Sample.dphi :=
  (((Grid.certified4608.dphi.short 2 0x1aed7 (by decide +kernel)).append (Grid.certified5120.dphi.slice (i:=203) (m:=1) (by decide +kernel))).append (Grid.certified6400.dphi.slice (i:=254) (m:=1) (by decide +kernel)))
private def q198xRead11 : Source := (((Grid.aux4608.dphi.pull 2 0x1b0d8).append 2 (Grid.aux5120.dphi.slice 204 1)).append 3 (Grid.aux6400.dphi.slice 255 1))
private theorem q198xRead11Ok : q198xRead11.Valid 4 Sample.dphi :=
  (((Grid.certified4608.dphi.short 2 0x1b0d8 (by decide +kernel)).append (Grid.certified5120.dphi.slice (i:=204) (m:=1) (by decide +kernel))).append (Grid.certified6400.dphi.slice (i:=255) (m:=1) (by decide +kernel)))
private def q198xRead12 : Source := (((Grid.aux5632.phi.pull 2 0x4824).append 2 (Grid.aux5888.phi.slice 142 1)).append 3 (Grid.aux6912.phi.slice 191 1))
private theorem q198xRead12Ok : q198xRead12.Valid 4 Sample.phi :=
  (((Grid.certified5632.phi.short 2 0x4824 (by decide +kernel)).append (Grid.certified5888.phi.slice (i:=142) (m:=1) (by decide +kernel))).append (Grid.certified6912.phi.slice (i:=191) (m:=1) (by decide +kernel)))
private def q198xRead13 : Source := (((Grid.aux5632.dphi.pull 2 0x4824).append 2 (Grid.aux5888.dphi.slice 142 1)).append 3 (Grid.aux6912.dphi.slice 191 1))
private theorem q198xRead13Ok : q198xRead13.Valid 4 Sample.dphi :=
  (((Grid.certified5632.dphi.short 2 0x4824 (by decide +kernel)).append (Grid.certified5888.dphi.slice (i:=142) (m:=1) (by decide +kernel))).append (Grid.certified6912.dphi.slice (i:=191) (m:=1) (by decide +kernel)))
private def q198xRead14 : Source := (((Grid.aux5632.dphi.pull 2 0x4a25).append 2 (Grid.aux5888.dphi.slice 143 1)).append 3 (Grid.aux6912.dphi.slice 192 1))
private theorem q198xRead14Ok : q198xRead14.Valid 4 Sample.dphi :=
  (((Grid.certified5632.dphi.short 2 0x4a25 (by decide +kernel)).append (Grid.certified5888.dphi.slice (i:=143) (m:=1) (by decide +kernel))).append (Grid.certified6912.dphi.slice (i:=192) (m:=1) (by decide +kernel)))
private def q198xRead15 : Source := (((Grid.aux4608.sinc.pull 2 0x1aed7).append 2 (Grid.aux5120.sinc.slice 203 1)).append 3 (Grid.aux6400.sinc.slice 254 1))
private theorem q198xRead15Ok : q198xRead15.Valid 4 Sample.sinc :=
  (((Grid.certified4608.sinc.short 2 0x1aed7 (by decide +kernel)).append (Grid.certified5120.sinc.slice (i:=203) (m:=1) (by decide +kernel))).append (Grid.certified6400.sinc.slice (i:=254) (m:=1) (by decide +kernel)))
private def q198xRead16 : Source := (((Grid.aux5632.sinc.pull 2 0x4a25).append 2 (Grid.aux5888.sinc.slice 143 1)).append 3 (Grid.aux6912.sinc.slice 192 1))
private theorem q198xRead16Ok : q198xRead16.Valid 4 Sample.sinc :=
  (((Grid.certified5632.sinc.short 2 0x4a25 (by decide +kernel)).append (Grid.certified5888.sinc.slice (i:=143) (m:=1) (by decide +kernel))).append (Grid.certified6912.sinc.slice (i:=192) (m:=1) (by decide +kernel)))
private def q198xRead17 : Source := (((Grid.aux4608.th.pull 2 0x1aed7).append 2 (Grid.aux5120.th.slice 203 1)).append 3 (Grid.aux6400.th.slice 254 1))
private theorem q198xRead17Ok : q198xRead17.Valid 4 Sample.th :=
  (((Grid.certified4608.th.short 2 0x1aed7 (by decide +kernel)).append (Grid.certified5120.th.slice (i:=203) (m:=1) (by decide +kernel))).append (Grid.certified6400.th.slice (i:=254) (m:=1) (by decide +kernel)))
private def q198xRead18 : Source := (((Grid.aux5632.th.pull 2 0x4a25).append 2 (Grid.aux5888.th.slice 143 1)).append 3 (Grid.aux6912.th.slice 192 1))
private theorem q198xRead18Ok : q198xRead18.Valid 4 Sample.th :=
  (((Grid.certified5632.th.short 2 0x4a25 (by decide +kernel)).append (Grid.certified5888.th.slice (i:=143) (m:=1) (by decide +kernel))).append (Grid.certified6912.th.slice (i:=192) (m:=1) (by decide +kernel)))
private def q198xRead19 : Source := (((Grid.page5632.discount.pull 2 0x10080).append 2 (Grid.page6144.discount.slice 384 1)).append 3 (Grid.page7168.discount.slice 128 1))
private theorem q198xRead19Ok : q198xRead19.Valid 4 Sample.v :=
  (((Grid.verified5632.1.pullFull 2 0x10080).append (Grid.verified6144.1.slice (i:=384) (m:=1) (by decide +kernel))).append (Grid.verified7168.1.slice (i:=128) (m:=1) (by decide +kernel)))
private def q198xRead20 : Source := (((Grid.page5120.price.pull 2 0x20100).append 2 (Grid.page6144.price.slice 0 1)).append 3 (Grid.page6656.price.slice 256 1))
private theorem q198xRead20Ok : q198xRead20.Valid 4 Sample.U :=
  (((Grid.verified5120.2.pullFull 2 0x20100).append (Grid.verified6144.2.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified6656.2.slice (i:=256) (m:=1) (by decide +kernel)))
private def q198xRead21 : Source := (((Grid.page6144.price.pull 2 0x201).append 2 (Grid.page6656.price.slice 257 1)).append 3 (Grid.page7680.price.slice 1 1))
private theorem q198xRead21Ok : q198xRead21.Valid 4 Sample.U :=
  (((Grid.verified6144.2.pullFull 2 0x201).append (Grid.verified6656.2.slice (i:=257) (m:=1) (by decide +kernel))).append (Grid.verified7680.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q198xRead22 : Source := (((Grid.page5632.price.pull 2 0x10080).append 2 (Grid.page6144.price.slice 384 1)).append 3 (Grid.page7168.price.slice 128 1))
private theorem q198xRead22Ok : q198xRead22.Valid 4 Sample.U :=
  (((Grid.verified5632.2.pullFull 2 0x10080).append (Grid.verified6144.2.slice (i:=384) (m:=1) (by decide +kernel))).append (Grid.verified7168.2.slice (i:=128) (m:=1) (by decide +kernel)))
private def q198xRead23 : Source := (((Grid.page5632.price.pull 2 0x10281).append 2 (Grid.page6144.price.slice 385 1)).append 3 (Grid.page7168.price.slice 129 1))
private theorem q198xRead23Ok : q198xRead23.Valid 4 Sample.U :=
  (((Grid.verified5632.2.pullFull 2 0x10281).append (Grid.verified6144.2.slice (i:=385) (m:=1) (by decide +kernel))).append (Grid.verified7168.2.slice (i:=129) (m:=1) (by decide +kernel)))
private def q198xRead24 : Source := ((Grid.page1536.discount.pull 3 0x49a1867).append 3 (Grid.page2048.discount.slice 339 1))
private theorem q198xRead24Ok : q198xRead24.Valid 4 Sample.v :=
  ((Grid.verified1536.1.pullFull 3 0x49a1867).append (Grid.verified2048.1.slice (i:=339) (m:=1) (by decide +kernel)))
private def q198xRead25 : Source := (((Grid.page512.discount.slice 289 1).append 1 (Grid.page1024.discount.slice 80 1)).append 2 ((Grid.page512.discount.slice 363 1).append 1 (Grid.page1024.discount.slice 311 1)))
private theorem q198xRead25Ok : q198xRead25.Valid 4 Sample.v :=
  (((Grid.verified512.1.slice (i:=289) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=80) (m:=1) (by decide +kernel))).append ((Grid.verified512.1.slice (i:=363) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=311) (m:=1) (by decide +kernel))))
def q198xInput : Cubes := ⟨⟨⟨0x040001b000000000000000000000000004000180000000000000000000000000040001500000000000000000000000000400015000000000,true⟩,⟨0x040001e0000000000000000000000000040001b0000000000000000000000000040001800000000000000000000000000400018000000000,true⟩⟩,⟨⟨0x040000999999999900000000000000000400007ae147ae140000000000000000040000999999999900000000000000000400009999999999,true⟩,⟨0x040000b851eb851f000000000000000004000099999999990000000000000000040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040002b52b5555580000000000000000040002b52b5555580000000000000000040001f67aaaaaad0000000000000000040001f67aaaaaad,true⟩,⟨0x040002e84555555a000000000000000004000375280000050000000000000000040002572aaaaaae0000000000000000040002572aaaaaae,true⟩⟩,⟨⟨0x040000a06d9ccbf0000000000000000004000083d316fa0e00000000000000000400008818bba7f7000000000000000004000065c9710607,true⟩,⟨0x040000ae32aef44a0000000000000000040000d1613e8894000000000000000004000096635d863900000000000000000400008818bba7f7,true⟩⟩⟩
def q198xLeaf : LeafData := ⟨⟨⟨q198xRead1,q198xRead2⟩,⟨⟨0x0400006ac0000000000000000000000004000047f000000000000000000000000400005ff000000000000000000000000400005ff0000000,true⟩,⟨q198xRead3,q198xRead4⟩⟩,⟨⟨0x04000024100000000000000000000000040000372000000000000000000000000400001dc000000000000000000000000400001dc0000000,true⟩,⟨q198xRead5,q198xRead6⟩⟩,⟨0x040001638e38e38d0000000000000000040001aaaaaaaaac0000000000000000040001638e38e38d0000000000000000040001638e38e38d,0x040001aaaaaaaaad000000000000000004000215555555580000000000000000040001aaaaaaaaad0000000000000000040001aaaaaaaaad⟩,⟨q198xRead7,q198xRead8⟩,⟨⟨q198xRead9,⟨q198xRead10,q198xRead11⟩⟩,⟨q198xRead12,⟨q198xRead13,q198xRead14⟩⟩⟩,⟨q198xRead15,q198xRead16⟩,⟨q198xRead17,q198xRead18⟩,⟨⟨0x04000100000000000000000000000000040001da7186338a0000000000000000040001000000000000000000000000000400010000000000,0x0400010000000000000000000000000004001278347e55260000000000000000040001000000000000000000000000000400010000000000⟩,⟨0x040000b1c71c71c50000000000000000040000d84d48c5a90000000000000000040000b1c71c71c50000000000000000040000b1c71c71c5,0x040000efe700c23900000000000000000400013dbc6428810000000000000000040000f76b4149a50000000000000000040000f76b4149a5⟩,⟨0x04000058931afaf900000000000000000400005377ff1a7500000000000000000400006effe4400600000000000000000400006effe44006,0x0400005e8ba28d0c00000000000000000400005e8ba28d0c0000000000000000040000826ce0f9a40000000000000000040000826ce0f9a4⟩,⟨0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x04000117ac5d2e7f000000000000000004000129508a99070000000000000000040001049524051900000000000000000400010495240519,true⟩⟩⟩,⟨⟨q198xRead19,none⟩,⟨⟨q198xRead20,q198xRead21⟩,⟨q198xRead22,q198xRead23⟩,q198xRead24,q198xRead25,⟨0x0400012e5eb3bd3300000000000000000400013a1a6f42ed000000000000000004000149870c3255000000000000000004000149870c3255,0x0400013a1a6f6c23000000000000000004000149870c634600000000000000000400015e467bd78200000000000000000400015e467bd782⟩,⟨0x0400013142d0bd3200000000000000000400011ca9482b160000000000000000040001099728628900000000000000000400010997286289,0x0400013142d5829700000000000000000400011ca94c5132000000000000000004000109972bff1a000000000000000004000109972bff1a⟩,⟨0x04000147346d60eb00000000000000000400013142d125cb00000000000000000400011ca948866200000000000000000400011ca9488662,0x040001473472dc3900000000000000000400013142d5eb2f00000000000000000400011ca94cac7f00000000000000000400011ca94cac7f⟩⟩,⟨⟨0x04000058931afaf900000000000000000400005377ff1a7500000000000000000400006effe4400600000000000000000400006effe44006,0x0400005e8ba28d0c00000000000000000400005e8ba28d0c0000000000000000040000826ce0f9a40000000000000000040000826ce0f9a4,0x0400005b7673567d000000000000000004000058a997fb78000000000000000004000077ee509b9c000000000000000004000077ee509b9c,0x0400005b7673567e000000000000000004000058a997fb79000000000000000004000077ee509b9d000000000000000004000077ee509b9d⟩,⟨0x0400005da197712d0000000000000000040000678d868c4200000000000000000400006b645d8c6d00000000000000000400006b645d8c6d,0x0400006189c0bf2700000000000000000400006f51b979f80000000000000000040000758e55f38c0000000000000000040000758e55f38c,0x0400005f8b73c48f00000000000000000400006b4bb1aab40000000000000000040000703e9146c70000000000000000040000703e9146c7,0x0400005f8b73c49000000000000000000400006b4bb1aab50000000000000000040000703e9146c80000000000000000040000703e9146c8⟩,⟨0x04000079555bad4b00000000000000000400006d756f6a40000000000000000004000061e6bc6875000000000000000004000061e6bc6875,0x040000855306ae06000000000000000004000079555bd23000000000000000000400006d756f8aa700000000000000000400006d756f8aa7,0x0400007f53d076e70000000000000000040000735e5f01da000000000000000004000067a0e461bc000000000000000004000067a0e461bc,0x0400007f53d076e80000000000000000040000735e5f01db000000000000000004000067a0e461bd000000000000000004000067a0e461bd⟩,⟨0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,0x0400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000⟩,⟨0x040000a6d0928bff000000000000000004000097fceb160c00000000000000000400009df3f14c4c00000000000000000400009df3f14c4c,0x040000b4e3671e3c0000000000000000040000aa9142d8ff0000000000000000040000b2079d813b0000000000000000040000b2079d813b,0x040000adfb4230880000000000000000040000a159e4e1d40000000000000000040000a8141eec0e0000000000000000040000a8141eec0e,0x040000adfb4230890000000000000000040000a159e4e1d50000000000000000040000a8141eec0f0000000000000000040000a8141eec0f⟩⟩,⟨0x0400013142d0bd3200000000000000000400011ca9482b160000000000000000040001099728628900000000000000000400010997286289,0x040001473472dc3900000000000000000400013142d5eb2f00000000000000000400011ca94cac7f00000000000000000400011ca94cac7f,0x0400013c13d744e6000000000000000004000126c7f07cc4000000000000000004000112ec950a84000000000000000004000112ec950a84,0x0400013c13d744e7000000000000000004000126c7f07cc5000000000000000004000112ec950a85000000000000000004000112ec950a85⟩,⟨0x040001ded475679500000000000000000400017614b6d9aa00000000000000000400019c69d7e83500000000000000000400019c69d7e835,0x04000268838702420000000000000000040001ff1b9d9fa30000000000000000040002488693168100000000000000000400024886931681,0x0400021f09fe1f880000000000000000040001b469788b310000000000000000040001e9649cc9cc0000000000000000040001e9649cc9cc,0x0400021f09fe1f890000000000000000040001b469788b320000000000000000040001e9649cc9cd0000000000000000040001e9649cc9cd⟩,⟨⟨0x040001638e38e38d0000000000000000040001aaaaaaaaac0000000000000000040001638e38e38d0000000000000000040001638e38e38d,0x040001aaaaaaaaad000000000000000004000215555555580000000000000000040001aaaaaaaaad0000000000000000040001aaaaaaaaad,0x04000183e0f83e0f0000000000000000040001da12f684c1000000000000000004000183e0f83e0f000000000000000004000183e0f83e0f,0x04000183e0f83e100000000000000000040001da12f684c2000000000000000004000183e0f83e10000000000000000004000183e0f83e10⟩,⟨0x040001ded475679500000000000000000400017614b6d9aa0000000000000000040001000000000000000000000000000400010000000000,0x04000268838702420000000000000000040001ff1b9d9fa30000000000000000040001000000000000000000000000000400010000000000,0x0400021f09fe1f880000000000000000040001b469788b310000000000000000040001000000000000000000000000000400010000000000,0x0400021f09fe1f890000000000000000040001b469788b320000000000000000040001000000000000000000000000000400010000000000⟩,0x040001ded475679500000000000000000400017614b6d9aa00000000000000000400019c69d7e83500000000000000000400019c69d7e835,0x04000268838702420000000000000000040001ff1b9d9fa30000000000000000040002488693168100000000000000000400024886931681⟩⟩,none⟩
theorem q198xLeafValid : q198xLeaf.Valid 4 := ⟨⟨⟨q198xRead1Ok,q198xRead2Ok⟩,⟨q198xRead3Ok,q198xRead4Ok⟩,⟨q198xRead5Ok,q198xRead6Ok⟩,⟨q198xRead7Ok,q198xRead8Ok⟩,⟨⟨q198xRead9Ok,⟨q198xRead10Ok,q198xRead11Ok⟩⟩,⟨q198xRead12Ok,⟨q198xRead13Ok,q198xRead14Ok⟩⟩⟩,⟨q198xRead15Ok,q198xRead16Ok⟩,⟨q198xRead17Ok,q198xRead18Ok⟩⟩,⟨⟨q198xRead19Ok,(by intro t ht; cases ht)⟩,⟨⟨q198xRead20Ok,q198xRead21Ok⟩,⟨q198xRead22Ok,q198xRead23Ok⟩,q198xRead24Ok,q198xRead25Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q198xCheck : Quick.LeafData.direct q198xLeaf 4 p13 .long q198xInput = true := by decide +kernel
theorem q198xDone  : Solved p13 .long 80 4 q198xInput := Quick.direct q198xLeafValid q198xCheck
end FreeOrder.FullInfo.Packed.GenLong13
