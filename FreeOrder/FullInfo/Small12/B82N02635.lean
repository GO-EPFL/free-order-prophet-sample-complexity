import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q186xRead1 : Source := ((Grid.page19968.discount.slice 0 1).append 1 (Grid.page21504.discount.slice 0 1))
private theorem q186xRead1Ok : q186xRead1.Valid 2 Sample.v :=
  ((Grid.verified19968.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified21504.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q186xRead2 : Source := ((Grid.page21504.discount.slice 0 1).append 1 (Grid.page23040.discount.slice 0 1))
private theorem q186xRead2Ok : q186xRead2.Valid 2 Sample.v :=
  ((Grid.verified21504.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified23040.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q186xRead3 : Source := (Grid.page512.discount.pull 2 0x1b4da)
private theorem q186xRead3Ok : q186xRead3.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x1b4da)
private def q186xRead4 : Source := (Grid.page512.discount.pull 2 0x1b6db)
private theorem q186xRead4Ok : q186xRead4.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x1b6db)
private def q186xRead5 : Source := (Grid.page1024.discount.slice 478 2)
private theorem q186xRead5Ok : q186xRead5.Valid 2 Sample.v :=
  (Grid.verified1024.1.slice (i:=478) (m:=2) (by decide +kernel))
private def q186xRead6 : Source := (Grid.page1024.discount.slice 479 2)
private theorem q186xRead6Ok : q186xRead6.Valid 2 Sample.v :=
  (Grid.verified1024.1.slice (i:=479) (m:=2) (by decide +kernel))
private def q186xRead7 : Source := ((Grid.page17920.discount.slice 81 1).append 1 (Grid.page19456.discount.slice 81 1))
private theorem q186xRead7Ok : q186xRead7.Valid 2 Sample.v :=
  ((Grid.verified17920.1.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.verified19456.1.slice (i:=81) (m:=1) (by decide +kernel)))
private def q186xRead8 : Source := ((Grid.page20480.discount.slice 181 1).append 1 (Grid.page22016.discount.slice 181 1))
private theorem q186xRead8Ok : q186xRead8.Valid 2 Sample.v :=
  ((Grid.verified20480.1.slice (i:=181) (m:=1) (by decide +kernel)).append (Grid.verified22016.1.slice (i:=181) (m:=1) (by decide +kernel)))
private def q186xRead9 : Source := (Grid.aux768.phi.pull 2 0x944a)
private theorem q186xRead9Ok : q186xRead9.Valid 2 Sample.phi :=
  (Grid.certified768.phi.short 2 0x944a (by decide +kernel))
private def q186xRead10 : Source := (Grid.aux768.dphi.pull 2 0x944a)
private theorem q186xRead10Ok : q186xRead10.Valid 2 Sample.dphi :=
  (Grid.certified768.dphi.short 2 0x944a (by decide +kernel))
private def q186xRead11 : Source := (Grid.aux768.dphi.pull 2 0x964b)
private theorem q186xRead11Ok : q186xRead11.Valid 2 Sample.dphi :=
  (Grid.certified768.dphi.short 2 0x964b (by decide +kernel))
private def q186xRead12 : Source := (Grid.aux1792.phi.pull 2 0x15cae)
private theorem q186xRead12Ok : q186xRead12.Valid 2 Sample.phi :=
  (Grid.certified1792.phi.short 2 0x15cae (by decide +kernel))
private def q186xRead13 : Source := (Grid.aux1792.dphi.pull 2 0x15cae)
private theorem q186xRead13Ok : q186xRead13.Valid 2 Sample.dphi :=
  (Grid.certified1792.dphi.short 2 0x15cae (by decide +kernel))
private def q186xRead14 : Source := (Grid.aux1792.dphi.pull 2 0x15eaf)
private theorem q186xRead14Ok : q186xRead14.Valid 2 Sample.dphi :=
  (Grid.certified1792.dphi.short 2 0x15eaf (by decide +kernel))
private def q186xRead15 : Source := (Grid.aux768.sinc.pull 2 0x944a)
private theorem q186xRead15Ok : q186xRead15.Valid 2 Sample.sinc :=
  (Grid.certified768.sinc.short 2 0x944a (by decide +kernel))
private def q186xRead16 : Source := (Grid.aux1792.sinc.pull 2 0x15eaf)
private theorem q186xRead16Ok : q186xRead16.Valid 2 Sample.sinc :=
  (Grid.certified1792.sinc.short 2 0x15eaf (by decide +kernel))
private def q186xRead17 : Source := (Grid.aux768.th.pull 2 0x944a)
private theorem q186xRead17Ok : q186xRead17.Valid 2 Sample.th :=
  (Grid.certified768.th.short 2 0x944a (by decide +kernel))
private def q186xRead18 : Source := (Grid.aux1792.th.pull 2 0x15eaf)
private theorem q186xRead18Ok : q186xRead18.Valid 2 Sample.th :=
  (Grid.certified1792.th.short 2 0x15eaf (by decide +kernel))
private def q186xRead19 : Source := ((Grid.page20480.discount.slice 256 1).append 1 (Grid.page22016.discount.slice 256 1))
private theorem q186xRead19Ok : q186xRead19.Valid 2 Sample.v :=
  ((Grid.verified20480.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified22016.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q186xRead20 : Source := ((Grid.page19968.price.slice 0 1).append 1 (Grid.page21504.price.slice 0 1))
private theorem q186xRead20Ok : q186xRead20.Valid 2 Sample.U :=
  ((Grid.verified19968.2.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified21504.2.slice (i:=0) (m:=1) (by decide +kernel)))
private def q186xRead21 : Source := ((Grid.page21504.price.slice 1 1).append 1 (Grid.page23040.price.slice 1 1))
private theorem q186xRead21Ok : q186xRead21.Valid 2 Sample.U :=
  ((Grid.verified21504.2.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified23040.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q186xRead22 : Source := ((Grid.page20480.price.slice 256 1).append 1 (Grid.page22016.price.slice 256 1))
private theorem q186xRead22Ok : q186xRead22.Valid 2 Sample.U :=
  ((Grid.verified20480.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified22016.2.slice (i:=256) (m:=1) (by decide +kernel)))
private def q186xRead23 : Source := ((Grid.page20480.price.slice 257 1).append 1 (Grid.page22016.price.slice 257 1))
private theorem q186xRead23Ok : q186xRead23.Valid 2 Sample.U :=
  ((Grid.verified20480.2.slice (i:=257) (m:=1) (by decide +kernel)).append (Grid.verified22016.2.slice (i:=257) (m:=1) (by decide +kernel)))
private def q186xRead24 : Source := (Grid.page3072.discount.pull 2 0x30b29)
private theorem q186xRead24Ok : q186xRead24.Valid 2 Sample.v :=
  (Grid.verified3072.1.pullFull 2 0x30b29)
private def q186xRead25 : Source := (Grid.page0.discount.pull 2 0x3fbf9)
private theorem q186xRead25Ok : q186xRead25.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x3fbf9)
def q186xInput : Cubes := ⟨⟨⟨0x04000540000000000000000000000000040004e000000000,true⟩,⟨0x040005a00000000000000000000000000400054000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x040000af86aaaaaa0000000000000000040000af86aaaaaa,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x0400009e743a0d0a00000000000000000400009e153d0dcb,true⟩,⟨0x040000e67a6d8e0a0000000000000000040000e60ee2e505,true⟩⟩⟩
def q186xLeaf : LeafData := ⟨⟨⟨q186xRead1,q186xRead2⟩,⟨⟨0x0400002da000000000000000000000000400002da0000000,true⟩,⟨q186xRead3,q186xRead4⟩⟩,⟨⟨0x0400005df000000000000000000000000400005de0000000,true⟩,⟨q186xRead5,q186xRead6⟩⟩,⟨0x040002155555555300000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f⟩,⟨q186xRead7,q186xRead8⟩,⟨⟨q186xRead9,⟨q186xRead10,q186xRead11⟩⟩,⟨q186xRead12,⟨q186xRead13,q186xRead14⟩⟩⟩,⟨q186xRead15,q186xRead16⟩,⟨q186xRead17,q186xRead18⟩,⟨⟨0x0400010001494a6c00000000000000000400010002b91faf,0x0400010004b6a6c500000000000000000400010009faafb2⟩,⟨0x0400011fef8471d600000000000000000400011ed5396d62,0x040001ce8dfd7efa0000000000000000040001cd9eaaf173⟩,⟨0x040001000000000000000000000000000400010000000000,0x040001755e7d42f80000000000000000040001755e7d42f8⟩,⟨0x040000d63152c0d00000000000000000040000d63386a51f,true⟩,⟨0x040000b4b3a0d0ac0000000000000000040000b4b3a0d0ac,true⟩⟩⟩,⟨⟨q186xRead19,none⟩,⟨⟨q186xRead20,q186xRead21⟩,⟨q186xRead22,q186xRead23⟩,q186xRead24,q186xRead25,⟨0x04000100ed371a6200000000000000000400010159b72b4e,0x0400010159b72da1000000000000000004000101f8392e44⟩,⟨0x040002abf8019dc00000000000000000040002969ea59367,0x040002abf81991800000000000000000040002969ebc0e57⟩,⟨0x040002bca2aeee550000000000000000040002abf8020416,0x040002bca2c8108e0000000000000000040002abf819f7d5⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000acf914c1ba0000000000000000040000acf914c1ba,0x040000d4536406d30000000000000000040000d4536406d3,0x040000c0ab580f1c0000000000000000040000c0ab580f1c,0x040000c0ab580f1d0000000000000000040000c0ab580f1d⟩,⟨0x040000f82f9343b30000000000000000040000f4c944b7e4,0x040000fa93e138aa0000000000000000040000f82f9350a2,0x040000f97ce3b7dd0000000000000000040000f6a21f33b0,0x040000f97ce3b7de0000000000000000040000f6a21f33b1⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000fea9e4d1380000000000000000040000fe0f6afa59,0x040000ff5e570d940000000000000000040000ff150cc361,0x040000ff1095c5410000000000000000040000fea43b391e,0x040000ff1095c5420000000000000000040000fea43b391f⟩⟩,⟨0x040002abf8019dc00000000000000000040002969ea59367,0x040002bca2c8108e0000000000000000040002abf819f7d5,0x040002b4d6b7aa710000000000000000040002a1ed67287c,0x040002b4d6b7aa720000000000000000040002a1ed67287d⟩,⟨0x0400be90f60caa810000000000000000040082f96184467a,0x04019464e7f71bbf0000000000000000040115ef8ed403ef,0x040110bbe37ed44f00000000000000000400bb727603cfc0,0x040110bbe37ed45000000000000000000400bb727603cfc1⟩,⟨⟨0x040002155555555300000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f,0x040002906906906d0000000000000000040002906906906d,0x040002906906906e0000000000000000040002906906906e⟩,⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,0x0400be90f60caa810000000000000000040082f96184467a,0x04019464e7f71bbf0000000000000000040115ef8ed403ef⟩⟩,none⟩
theorem q186xLeafValid : q186xLeaf.Valid 2 := ⟨⟨⟨q186xRead1Ok,q186xRead2Ok⟩,⟨q186xRead3Ok,q186xRead4Ok⟩,⟨q186xRead5Ok,q186xRead6Ok⟩,⟨q186xRead7Ok,q186xRead8Ok⟩,⟨⟨q186xRead9Ok,⟨q186xRead10Ok,q186xRead11Ok⟩⟩,⟨q186xRead12Ok,⟨q186xRead13Ok,q186xRead14Ok⟩⟩⟩,⟨q186xRead15Ok,q186xRead16Ok⟩,⟨q186xRead17Ok,q186xRead18Ok⟩⟩,⟨⟨q186xRead19Ok,(by intro t ht; cases ht)⟩,⟨⟨q186xRead20Ok,q186xRead21Ok⟩,⟨q186xRead22Ok,q186xRead23Ok⟩,q186xRead24Ok,q186xRead25Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q186xCheck : q186xLeaf.direct 2 p12 .small q186xInput = true := by decide +kernel
theorem q186xDone  : Solved p12 .small 82 2 q186xInput := q186xLeafValid.direct q186xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
