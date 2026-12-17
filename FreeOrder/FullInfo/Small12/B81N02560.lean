import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q169xRead1 : Source := ((Grid.page12288.discount.slice 0 1).append 1 (Grid.page13824.discount.pull 2 0x0))
private theorem q169xRead1Ok : q169xRead1.Valid 3 Sample.v :=
  ((Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified13824.1.pullFull 2 0x0))
private def q169xRead2 : Source := ((Grid.page13824.discount.slice 0 1).append 1 (Grid.page15360.discount.pull 2 0x0))
private theorem q169xRead2Ok : q169xRead2.Valid 3 Sample.v :=
  ((Grid.verified13824.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified15360.1.pullFull 2 0x0))
private def q169xRead3 : Source := (Grid.page512.discount.pull 3 0x35daed3)
private theorem q169xRead3Ok : q169xRead3.Valid 3 Sample.v :=
  (Grid.verified512.1.pullFull 3 0x35daed3)
private def q169xRead4 : Source := (Grid.page512.discount.pull 3 0x361b0d4)
private theorem q169xRead4Ok : q169xRead4.Valid 3 Sample.v :=
  (Grid.verified512.1.pullFull 3 0x361b0d4)
private def q169xRead5 : Source := (Grid.page1024.discount.pull 3 0x76bb5d4)
private theorem q169xRead5Ok : q169xRead5.Valid 3 Sample.v :=
  (Grid.verified1024.1.pullFull 3 0x76bb5d4)
private def q169xRead6 : Source := (Grid.page1024.discount.pull 3 0x76fb7d5)
private theorem q169xRead6Ok : q169xRead6.Valid 3 Sample.v :=
  (Grid.verified1024.1.pullFull 3 0x76fb7d5)
private def q169xRead7 : Source := ((Grid.page10752.discount.slice 502 1).append 1 (Grid.page12288.discount.pull 2 0x17bf3))
private theorem q169xRead7Ok : q169xRead7.Valid 3 Sample.v :=
  ((Grid.verified10752.1.slice (i:=502) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.pullFull 2 0x17bf3))
private def q169xRead8 : Source := ((Grid.page12800.discount.slice 301 1).append 1 (Grid.page14336.discount.pull 2 0x25329))
private theorem q169xRead8Ok : q169xRead8.Valid 3 Sample.v :=
  ((Grid.verified12800.1.slice (i:=301) (m:=1) (by decide +kernel)).append (Grid.verified14336.1.pullFull 2 0x25329))
private def q169xRead9 : Source := (Grid.aux512.phi.pull 3 0x35daed3)
private theorem q169xRead9Ok : q169xRead9.Valid 3 Sample.phi :=
  (Grid.certified512.phi.short 3 0x35daed3 (by decide +kernel))
private def q169xRead10 : Source := (Grid.aux512.dphi.pull 3 0x35daed3)
private theorem q169xRead10Ok : q169xRead10.Valid 3 Sample.dphi :=
  (Grid.certified512.dphi.short 3 0x35daed3 (by decide +kernel))
private def q169xRead11 : Source := (Grid.aux512.dphi.pull 3 0x361b0d4)
private theorem q169xRead11Ok : q169xRead11.Valid 3 Sample.dphi :=
  (Grid.certified512.dphi.short 3 0x361b0d4 (by decide +kernel))
private def q169xRead12 : Source := ((Grid.aux1024.phi.pull 2 0x1809).append 2 (Grid.aux1280.phi.slice 66 1))
private theorem q169xRead12Ok : q169xRead12.Valid 3 Sample.phi :=
  ((Grid.certified1024.phi.short 2 0x1809 (by decide +kernel)).append (Grid.certified1280.phi.slice (i:=66) (m:=1) (by decide +kernel)))
private def q169xRead13 : Source := ((Grid.aux1024.dphi.pull 2 0x1809).append 2 (Grid.aux1280.dphi.slice 66 1))
private theorem q169xRead13Ok : q169xRead13.Valid 3 Sample.dphi :=
  ((Grid.certified1024.dphi.short 2 0x1809 (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=66) (m:=1) (by decide +kernel)))
private def q169xRead14 : Source := ((Grid.aux1024.dphi.pull 2 0x1a0a).append 2 (Grid.aux1280.dphi.slice 67 1))
private theorem q169xRead14Ok : q169xRead14.Valid 3 Sample.dphi :=
  ((Grid.certified1024.dphi.short 2 0x1a0a (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=67) (m:=1) (by decide +kernel)))
private def q169xRead15 : Source := (Grid.aux512.sinc.pull 3 0x35daed3)
private theorem q169xRead15Ok : q169xRead15.Valid 3 Sample.sinc :=
  (Grid.certified512.sinc.short 3 0x35daed3 (by decide +kernel))
private def q169xRead16 : Source := ((Grid.aux1024.sinc.pull 2 0x1a0a).append 2 (Grid.aux1280.sinc.slice 67 1))
private theorem q169xRead16Ok : q169xRead16.Valid 3 Sample.sinc :=
  ((Grid.certified1024.sinc.short 2 0x1a0a (by decide +kernel)).append (Grid.certified1280.sinc.slice (i:=67) (m:=1) (by decide +kernel)))
private def q169xRead17 : Source := (Grid.aux512.th.pull 3 0x35daed3)
private theorem q169xRead17Ok : q169xRead17.Valid 3 Sample.th :=
  (Grid.certified512.th.short 3 0x35daed3 (by decide +kernel))
private def q169xRead18 : Source := ((Grid.aux1024.th.pull 2 0x1a0a).append 2 (Grid.aux1280.th.slice 67 1))
private theorem q169xRead18Ok : q169xRead18.Valid 3 Sample.th :=
  ((Grid.certified1024.th.short 2 0x1a0a (by decide +kernel)).append (Grid.certified1280.th.slice (i:=67) (m:=1) (by decide +kernel)))
private def q169xRead19 : Source := ((Grid.page12800.discount.slice 256 1).append 1 (Grid.page14336.discount.pull 2 0x20100))
private theorem q169xRead19Ok : q169xRead19.Valid 3 Sample.v :=
  ((Grid.verified12800.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified14336.1.pullFull 2 0x20100))
private def q169xRead20 : Source := ((Grid.page12288.price.slice 0 1).append 1 (Grid.page13824.price.pull 2 0x0))
private theorem q169xRead20Ok : q169xRead20.Valid 3 Sample.U :=
  ((Grid.verified12288.2.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified13824.2.pullFull 2 0x0))
private def q169xRead21 : Source := ((Grid.page13824.price.slice 1 1).append 1 (Grid.page15360.price.pull 2 0x201))
private theorem q169xRead21Ok : q169xRead21.Valid 3 Sample.U :=
  ((Grid.verified13824.2.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified15360.2.pullFull 2 0x201))
private def q169xRead22 : Source := ((Grid.page12800.price.slice 256 1).append 1 (Grid.page14336.price.pull 2 0x20100))
private theorem q169xRead22Ok : q169xRead22.Valid 3 Sample.U :=
  ((Grid.verified12800.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified14336.2.pullFull 2 0x20100))
private def q169xRead23 : Source := ((Grid.page12800.price.slice 257 1).append 1 (Grid.page14336.price.pull 2 0x20301))
private theorem q169xRead23Ok : q169xRead23.Valid 3 Sample.U :=
  ((Grid.verified12800.2.slice (i:=257) (m:=1) (by decide +kernel)).append (Grid.verified14336.2.pullFull 2 0x20301))
private def q169xRead24 : Source := (((Grid.page1024.discount.slice 212 1).append 1 (Grid.page1536.discount.slice 279 1)).append 2 (Grid.page2048.discount.slice 179 1))
private theorem q169xRead24Ok : q169xRead24.Valid 3 Sample.v :=
  (((Grid.verified1024.1.slice (i:=212) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=279) (m:=1) (by decide +kernel))).append (Grid.verified2048.1.slice (i:=179) (m:=1) (by decide +kernel)))
private def q169xRead25 : Source := (Grid.page0.discount.pull 3 0x65ad95b)
private theorem q169xRead25Ok : q169xRead25.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x65ad95b)
def q169xInput : Cubes := ⟨⟨⟨0x04000360000000000000000000000000040003600000000000000000000000000400030000000000,true⟩,⟨0x040003c0000000000000000000000000040003c00000000000000000000000000400036000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x04000086feffffff00000000000000000400005ea955555400000000000000000400005e23ffffff,true⟩,⟨0x040000af54aaaaaa000000000000000004000086feffffff0000000000000000040000869affffff,true⟩⟩,⟨⟨0x040000aea67c696b0000000000000000040000aea67c696b000000000000000004000075903ea9de,true⟩,⟨0x040000e48c18046f0000000000000000040000e48c18046f0000000000000000040000abbdc5666b,true⟩⟩⟩
def q169xLeaf : LeafData := ⟨⟨⟨q169xRead1,q169xRead2⟩,⟨⟨0x0400002d7000000000000000000000000400002d7000000000000000000000000400002d30000000,true⟩,⟨q169xRead3,q169xRead4⟩⟩,⟨⟨0x0400005da000000000000000000000000400005da000000000000000000000000400005d40000000,true⟩,⟨q169xRead5,q169xRead6⟩⟩,⟨0x04000215555555530000000000000000040002155555555300000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f0000000000000000040003555555555f⟩,⟨q169xRead7,q169xRead8⟩,⟨⟨q169xRead9,⟨q169xRead10,q169xRead11⟩⟩,⟨q169xRead12,⟨q169xRead13,q169xRead14⟩⟩⟩,⟨q169xRead15,q169xRead16⟩,⟨q169xRead17,q169xRead18⟩,⟨⟨0x0400010033bc06a300000000000000000400010033bc06a30000000000000000040001006d67801e,0x04000100946dda6c0000000000000000040001007f8da8ad0000000000000000040001010e389540⟩,⟨0x040001150fdc0d46000000000000000004000116003c2bbe000000000000000004000110a39ec3e7,0x040001c3afb355970000000000000000040001c3b813ce610000000000000000040001bdf841ebb8⟩,⟨0x04000175c8f707c20000000000000000040001e5774526730000000000000000040001e6dfedb1d8,0x040001e5774526740000000000000000040002b451dd18ca0000000000000000040002b826691e95⟩,⟨0x040000d66d68a2d40000000000000000040000d664af595f0000000000000000040000d6a046db0e,true⟩,⟨0x040000959c8b88ab0000000000000000040000834786829a00000000000000000400008317593350,true⟩⟩⟩,⟨⟨q169xRead19,none⟩,⟨⟨q169xRead20,q169xRead21⟩,⟨q169xRead22,q169xRead23⟩,q169xRead24,q169xRead25,⟨0x040001062a60fdd80000000000000000040001062a60fdd800000000000000000400010911f8d9d2,0x0400010911f8e44b00000000000000000400010911f8e44b00000000000000000400010d69cdf501⟩,⟨0x040002092dfeb9110000000000000000040002092dfeb9110000000000000000040001d983e1f552,0x040002092e0ca15e0000000000000000040002092e0ca15e0000000000000000040001d983ed7030⟩,⟨0x04000234dfc03fdb000000000000000004000234dfc03fdb0000000000000000040002092dff6a2c,0x04000234dfd09627000000000000000004000234dfd096270000000000000000040002092e0d5279⟩⟩,⟨⟨0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000⟩,⟨0x040000c0a9b95b340000000000000000040000cc4a5c4bfb0000000000000000040000cc68f21c29,0x040000d9695c9f740000000000000000040000d9695c9f740000000000000000040000d9978f610f,0x040000cf0e4825f40000000000000000040000d2a59aa9630000000000000000040000d2cb8be40c,0x040000cf0e4825f50000000000000000040000d2a59aa9640000000000000000040000d2cb8be40d⟩,⟨0x040000d464caaf8a0000000000000000040000d464caaf8a0000000000000000040000c51de63220,0x040000e057f9f6430000000000000000040000e057f9f6430000000000000000040000d464cad7e0,0x040000dac3c586140000000000000000040000dac3c586140000000000000000040000cd2f91ca22,0x040000dac3c586150000000000000000040000dac3c586150000000000000000040000cd2f91ca23⟩,⟨0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000⟩,⟨0x040000fa234cfc990000000000000000040000fb766a74520000000000000000040000f978273a0e,0x040000fcdd34c6160000000000000000040000fdcafffee90000000000000000040000fcd1975e42,0x040000fbac39adfc0000000000000000040000fcc89291770000000000000000040000fb5d5f600f,0x040000fbac39adfd0000000000000000040000fcc89291780000000000000000040000fb5d5f6010⟩⟩,⟨0x040002092dfeb9110000000000000000040002092dfeb9110000000000000000040001d983e1f552,0x04000234dfd09627000000000000000004000234dfd096270000000000000000040002092e0d5279,0x0400021f9eb9da0100000000000000000400021f9eb9da010000000000000000040001f1bcb10508,0x0400021f9eb9da0200000000000000000400021f9eb9da020000000000000000040001f1bcb10509⟩,⟨0x04002aab995536ec00000000000000000400376b647bef8300000000000000000400263323c76111,0x040050a28924c6fc0000000000000000040072fe2fcdd118000000000000000004004f787c9b4c7a,0x04003a28f8aec1b5000000000000000004004e96db1c28f200000000000000000400363a921b8346,0x04003a28f8aec1b6000000000000000004004e96db1c28f300000000000000000400363a921b8347⟩,⟨⟨0x04000215555555530000000000000000040002155555555300000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f0000000000000000040003555555555f,0x040002906906906d0000000000000000040002906906906d0000000000000000040002906906906d,0x040002906906906e0000000000000000040002906906906e0000000000000000040002906906906e⟩,⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,0x04000100000000000000000000000000040001000000000000000000000000000400010000000000⟩,0x04002aab995536ec00000000000000000400376b647bef8300000000000000000400263323c76111,0x040050a28924c6fc0000000000000000040072fe2fcdd118000000000000000004004f787c9b4c7a⟩⟩,none⟩
theorem q169xLeafValid : q169xLeaf.Valid 3 := ⟨⟨⟨q169xRead1Ok,q169xRead2Ok⟩,⟨q169xRead3Ok,q169xRead4Ok⟩,⟨q169xRead5Ok,q169xRead6Ok⟩,⟨q169xRead7Ok,q169xRead8Ok⟩,⟨⟨q169xRead9Ok,⟨q169xRead10Ok,q169xRead11Ok⟩⟩,⟨q169xRead12Ok,⟨q169xRead13Ok,q169xRead14Ok⟩⟩⟩,⟨q169xRead15Ok,q169xRead16Ok⟩,⟨q169xRead17Ok,q169xRead18Ok⟩⟩,⟨⟨q169xRead19Ok,(by intro t ht; cases ht)⟩,⟨⟨q169xRead20Ok,q169xRead21Ok⟩,⟨q169xRead22Ok,q169xRead23Ok⟩,q169xRead24Ok,q169xRead25Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q169xCheck : q169xLeaf.direct 3 p12 .small q169xInput = true := by decide +kernel
theorem q169xDone  : Solved p12 .small 81 3 q169xInput := q169xLeafValid.direct q169xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
