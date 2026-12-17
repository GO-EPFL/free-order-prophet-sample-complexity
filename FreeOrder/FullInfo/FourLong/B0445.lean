import FreeOrder.FullInfo.FastPayment
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.MiddleFour
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFourLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q445xRead1 : Source := (((Grid.page12288.discount.append 512 Grid.page12800.discount).append 1024 (Grid.page13312.discount.append 512 Grid.page13824.discount)).append 2048 Grid.page14336.discount)
private theorem q445xRead1Ok : q445xRead1.Valid 2560 Sample.v := (((Grid.verified12288.1.append Grid.verified12800.1).append (Grid.verified13312.1.append Grid.verified13824.1)).append Grid.verified14336.1)
private def q445xRead2 : Source := (q445xRead1.block 6 0x90007800600048003000180)
private theorem q445xRead2Ok : q445xRead2.Valid 6 Sample.v := (q445xRead1Ok.block (m:=6) (code:=0x90007800600048003000180) (by decide +kernel))
private def q445xRead3 : Source := (((Grid.page12800.discount.slice 256 1).append 1 (Grid.page13824.discount.pull 3 0x6000000)).append 4 ((Grid.page14336.discount.slice 256 1).append 1 (Grid.page15360.discount.slice 0 1)))
private theorem q445xRead3Ok : q445xRead3.Valid 6 Sample.v :=
  (((Grid.verified12800.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified13824.1.pullFull 3 0x6000000)).append ((Grid.verified14336.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified15360.1.slice (i:=0) (m:=1) (by decide +kernel))))
private def q445xRead4 : Source := (Grid.page0.discount.pull 6 0x783c1d8ec743a)
private theorem q445xRead4Ok : q445xRead4.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x783c1d8ec743a)
private def q445xRead5 : Source := (Grid.page0.discount.pull 6 0x7a3d1e0f0763b)
private theorem q445xRead5Ok : q445xRead5.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x7a3d1e0f0763b)
private def q445xRead6 : Source := (Grid.page6144.discount.pull 6 0x26b2d9246214fa)
private theorem q445xRead6Ok : q445xRead6.Valid 6 Sample.v :=
  (Grid.verified6144.1.pullFull 6 0x26b2d9246214fa)
private def q445xRead7 : Source := (Grid.page6144.discount.pull 6 0x26d2e92c6616fb)
private theorem q445xRead7Ok : q445xRead7.Valid 6 Sample.v :=
  (Grid.verified6144.1.pullFull 6 0x26d2e92c6616fb)
private def q445xRead8 : Source := (((Grid.page11264.discount.slice 228 1).append 1 (Grid.page12288.discount.pull 2 0x1c0d9)).append 3 ((Grid.page12800.discount.pull 2 0x3c060).append 2 (Grid.page13312.discount.slice 226 1)))
private theorem q445xRead8Ok : q445xRead8.Valid 6 Sample.v :=
  (((Grid.verified11264.1.slice (i:=228) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.pullFull 2 0x1c0d9)).append ((Grid.verified12800.1.pullFull 2 0x3c060).append (Grid.verified13312.1.slice (i:=226) (m:=1) (by decide +kernel))))
private def q445xRead9 : Source := (((Grid.page12288.discount.slice 105 1).append 1 (Grid.page13312.discount.pull 3 0x6743ad1)).append 4 ((Grid.page13824.discount.slice 285 1).append 1 (Grid.page14336.discount.slice 361 1)))
private theorem q445xRead9Ok : q445xRead9.Valid 6 Sample.v :=
  (((Grid.verified12288.1.slice (i:=105) (m:=1) (by decide +kernel)).append (Grid.verified13312.1.pullFull 3 0x6743ad1)).append ((Grid.verified13824.1.slice (i:=285) (m:=1) (by decide +kernel)).append (Grid.verified14336.1.slice (i:=361) (m:=1) (by decide +kernel))))
private def q445xRead10 : Source := (((Grid.aux512.phi.slice 150 1).append 1 (Grid.aux256.phi.pull 4 0x71389c42e)).append 5 (Grid.aux512.phi.slice 150 1))
private theorem q445xRead10Ok : q445xRead10.Valid 6 Sample.phi :=
  (((Grid.certified512.phi.slice (i:=150) (m:=1) (by decide +kernel)).append (Grid.certified256.phi.short 4 0x71389c42e (by decide +kernel))).append (Grid.certified512.phi.slice (i:=150) (m:=1) (by decide +kernel)))
private def q445xRead11 : Source := (((Grid.aux512.dphi.slice 150 1).append 1 (Grid.aux256.dphi.pull 4 0x71389c42e)).append 5 (Grid.aux512.dphi.slice 150 1))
private theorem q445xRead11Ok : q445xRead11.Valid 6 Sample.dphi :=
  (((Grid.certified512.dphi.slice (i:=150) (m:=1) (by decide +kernel)).append (Grid.certified256.dphi.short 4 0x71389c42e (by decide +kernel))).append (Grid.certified512.dphi.slice (i:=150) (m:=1) (by decide +kernel)))
private def q445xRead12 : Source := (((Grid.aux512.dphi.slice 151 1).append 1 (Grid.aux256.dphi.pull 4 0x71b8dc62f)).append 5 (Grid.aux512.dphi.slice 151 1))
private theorem q445xRead12Ok : q445xRead12.Valid 6 Sample.dphi :=
  (((Grid.certified512.dphi.slice (i:=151) (m:=1) (by decide +kernel)).append (Grid.certified256.dphi.short 4 0x71b8dc62f (by decide +kernel))).append (Grid.certified512.dphi.slice (i:=151) (m:=1) (by decide +kernel)))
private def q445xRead13 : Source := (((Grid.aux1024.phi.slice 155 1).append 1 (Grid.aux512.phi.slice 38 1)).append 2 ((Grid.aux768.phi.pull 3 0x27d3e9f).append 3 (Grid.aux1024.phi.slice 29 1)))
private theorem q445xRead13Ok : q445xRead13.Valid 6 Sample.phi :=
  (((Grid.certified1024.phi.slice (i:=155) (m:=1) (by decide +kernel)).append (Grid.certified512.phi.slice (i:=38) (m:=1) (by decide +kernel))).append ((Grid.certified768.phi.short 3 0x27d3e9f (by decide +kernel)).append (Grid.certified1024.phi.slice (i:=29) (m:=1) (by decide +kernel))))
private def q445xRead14 : Source := (((Grid.aux1024.dphi.slice 155 1).append 1 (Grid.aux512.dphi.slice 38 1)).append 2 ((Grid.aux768.dphi.pull 3 0x27d3e9f).append 3 (Grid.aux1024.dphi.slice 29 1)))
private theorem q445xRead14Ok : q445xRead14.Valid 6 Sample.dphi :=
  (((Grid.certified1024.dphi.slice (i:=155) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=38) (m:=1) (by decide +kernel))).append ((Grid.certified768.dphi.short 3 0x27d3e9f (by decide +kernel)).append (Grid.certified1024.dphi.slice (i:=29) (m:=1) (by decide +kernel))))
private def q445xRead15 : Source := (((Grid.aux1024.dphi.slice 156 1).append 1 (Grid.aux512.dphi.slice 39 1)).append 2 ((Grid.aux768.dphi.pull 3 0x28140a0).append 3 (Grid.aux1024.dphi.slice 30 1)))
private theorem q445xRead15Ok : q445xRead15.Valid 6 Sample.dphi :=
  (((Grid.certified1024.dphi.slice (i:=156) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=39) (m:=1) (by decide +kernel))).append ((Grid.certified768.dphi.short 3 0x28140a0 (by decide +kernel)).append (Grid.certified1024.dphi.slice (i:=30) (m:=1) (by decide +kernel))))
private def q445xRead16 : Source := (((Grid.aux512.sinc.slice 150 1).append 1 (Grid.aux256.sinc.pull 4 0x71389c42e)).append 5 (Grid.aux512.sinc.slice 150 1))
private theorem q445xRead16Ok : q445xRead16.Valid 6 Sample.sinc :=
  (((Grid.certified512.sinc.slice (i:=150) (m:=1) (by decide +kernel)).append (Grid.certified256.sinc.short 4 0x71389c42e (by decide +kernel))).append (Grid.certified512.sinc.slice (i:=150) (m:=1) (by decide +kernel)))
private def q445xRead17 : Source := (((Grid.aux1024.sinc.slice 156 1).append 1 (Grid.aux512.sinc.slice 39 1)).append 2 ((Grid.aux768.sinc.pull 3 0x28140a0).append 3 (Grid.aux1024.sinc.slice 30 1)))
private theorem q445xRead17Ok : q445xRead17.Valid 6 Sample.sinc :=
  (((Grid.certified1024.sinc.slice (i:=156) (m:=1) (by decide +kernel)).append (Grid.certified512.sinc.slice (i:=39) (m:=1) (by decide +kernel))).append ((Grid.certified768.sinc.short 3 0x28140a0 (by decide +kernel)).append (Grid.certified1024.sinc.slice (i:=30) (m:=1) (by decide +kernel))))
private def q445xRead18 : Source := (((Grid.aux512.th.slice 150 1).append 1 (Grid.aux256.th.pull 4 0x71389c42e)).append 5 (Grid.aux512.th.slice 150 1))
private theorem q445xRead18Ok : q445xRead18.Valid 6 Sample.th :=
  (((Grid.certified512.th.slice (i:=150) (m:=1) (by decide +kernel)).append (Grid.certified256.th.short 4 0x71389c42e (by decide +kernel))).append (Grid.certified512.th.slice (i:=150) (m:=1) (by decide +kernel)))
private def q445xRead19 : Source := (((Grid.aux1024.th.slice 156 1).append 1 (Grid.aux512.th.slice 39 1)).append 2 ((Grid.aux768.th.pull 3 0x28140a0).append 3 (Grid.aux1024.th.slice 30 1)))
private theorem q445xRead19Ok : q445xRead19.Valid 6 Sample.th :=
  (((Grid.certified1024.th.slice (i:=156) (m:=1) (by decide +kernel)).append (Grid.certified512.th.slice (i:=39) (m:=1) (by decide +kernel))).append ((Grid.certified768.th.short 3 0x28140a0 (by decide +kernel)).append (Grid.certified1024.th.slice (i:=30) (m:=1) (by decide +kernel))))
private def q445xRead20 : Source := (((Grid.page12800.discount.append 512 Grid.page13312.discount).append 1024 (Grid.page13824.discount.append 512 Grid.page14336.discount)).append 2048 Grid.page14848.discount)
private theorem q445xRead20Ok : q445xRead20.Valid 2560 Sample.v := (((Grid.verified12800.1.append Grid.verified13312.1).append (Grid.verified13824.1.append Grid.verified14336.1)).append Grid.verified14848.1)
private def q445xRead21 : Source := (q445xRead20.block 6 0x880064004c0034002800040)
private theorem q445xRead21Ok : q445xRead21.Valid 6 Sample.v := (q445xRead20Ok.block (m:=6) (code:=0x880064004c0034002800040) (by decide +kernel))
private def q445xRead22 : Source := (((Grid.aux768.phi.slice 135 1).append 1 (Grid.aux256.phi.slice 161 1)).append 2 ((Grid.aux512.phi.pull 3 0x2bd5eaf).append 3 (Grid.aux768.phi.slice 81 1)))
private theorem q445xRead22Ok : q445xRead22.Valid 6 Sample.phi :=
  (((Grid.certified768.phi.slice (i:=135) (m:=1) (by decide +kernel)).append (Grid.certified256.phi.slice (i:=161) (m:=1) (by decide +kernel))).append ((Grid.certified512.phi.short 3 0x2bd5eaf (by decide +kernel)).append (Grid.certified768.phi.slice (i:=81) (m:=1) (by decide +kernel))))
private def q445xRead23 : Source := (((Grid.aux768.dphi.slice 135 1).append 1 (Grid.aux256.dphi.slice 161 1)).append 2 ((Grid.aux512.dphi.pull 3 0x2bd5eaf).append 3 (Grid.aux768.dphi.slice 81 1)))
private theorem q445xRead23Ok : q445xRead23.Valid 6 Sample.dphi :=
  (((Grid.certified768.dphi.slice (i:=135) (m:=1) (by decide +kernel)).append (Grid.certified256.dphi.slice (i:=161) (m:=1) (by decide +kernel))).append ((Grid.certified512.dphi.short 3 0x2bd5eaf (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=81) (m:=1) (by decide +kernel))))
private def q445xRead24 : Source := (((Grid.aux768.dphi.slice 136 1).append 1 (Grid.aux256.dphi.slice 162 1)).append 2 ((Grid.aux512.dphi.pull 3 0x2c160b0).append 3 (Grid.aux768.dphi.slice 82 1)))
private theorem q445xRead24Ok : q445xRead24.Valid 6 Sample.dphi :=
  (((Grid.certified768.dphi.slice (i:=136) (m:=1) (by decide +kernel)).append (Grid.certified256.dphi.slice (i:=162) (m:=1) (by decide +kernel))).append ((Grid.certified512.dphi.short 3 0x2c160b0 (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=82) (m:=1) (by decide +kernel))))
private def q445xRead25 : Source := (((Grid.page12288.price.append 512 Grid.page12800.price).append 1024 (Grid.page13312.price.append 512 Grid.page13824.price)).append 2048 Grid.page14336.price)
private theorem q445xRead25Ok : q445xRead25.Valid 2560 Sample.U := (((Grid.verified12288.2.append Grid.verified12800.2).append (Grid.verified13312.2.append Grid.verified13824.2)).append Grid.verified14336.2)
private def q445xRead26 : Source := (q445xRead25.block 6 0x90007800600048003000180)
private theorem q445xRead26Ok : q445xRead26.Valid 6 Sample.U := (q445xRead25Ok.block (m:=6) (code:=0x90007800600048003000180) (by decide +kernel))
private def q445xRead27 : Source := (((Grid.page12800.price.slice 257 1).append 1 (Grid.page13824.price.pull 3 0x6040201)).append 4 ((Grid.page14336.price.slice 257 1).append 1 (Grid.page15360.price.slice 1 1)))
private theorem q445xRead27Ok : q445xRead27.Valid 6 Sample.U :=
  (((Grid.verified12800.2.slice (i:=257) (m:=1) (by decide +kernel)).append (Grid.verified13824.2.pullFull 3 0x6040201)).append ((Grid.verified14336.2.slice (i:=257) (m:=1) (by decide +kernel)).append (Grid.verified15360.2.slice (i:=1) (m:=1) (by decide +kernel))))
private def q445xRead28 : Source := (((Grid.page12800.price.append 512 Grid.page13312.price).append 1024 (Grid.page13824.price.append 512 Grid.page14336.price)).append 2048 Grid.page14848.price)
private theorem q445xRead28Ok : q445xRead28.Valid 2560 Sample.U := (((Grid.verified12800.2.append Grid.verified13312.2).append (Grid.verified13824.2.append Grid.verified14336.2)).append Grid.verified14848.2)
private def q445xRead29 : Source := (q445xRead28.block 6 0x880064004c0034002800040)
private theorem q445xRead29Ok : q445xRead29.Valid 6 Sample.U := (q445xRead28Ok.block (m:=6) (code:=0x880064004c0034002800040) (by decide +kernel))
private def q445xRead30 : Source := (q445xRead28.block 6 0x881064104c1034102810041)
private theorem q445xRead30Ok : q445xRead30.Valid 6 Sample.U := (q445xRead28Ok.block (m:=6) (code:=0x881064104c1034102810041) (by decide +kernel))
private def q445xRead31 : Source := (Grid.page0.discount.pull 6 0x2c555a751e6339)
private theorem q445xRead31Ok : q445xRead31.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x2c555a751e6339)
private def q445xRead32 : Source := (Grid.page0.discount.pull 6 0xee773b9dcda76)
private theorem q445xRead32Ok : q445xRead32.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0xee773b9dcda76)
private def q445xRead33 : Source := (((Grid.aux768.psi.slice 135 1).append 1 (Grid.aux256.psi.slice 161 1)).append 2 ((Grid.aux512.psi.pull 3 0x2bd5eaf).append 3 (Grid.aux768.psi.slice 81 1)))
private theorem q445xRead33Ok : q445xRead33.Valid 6 Sample.psi :=
  (((Grid.certified768.psi.slice (i:=135) (m:=1) (by decide +kernel)).append (Grid.certified256.psi.slice (i:=161) (m:=1) (by decide +kernel))).append ((Grid.certified512.psi.short 3 0x2bd5eaf (by decide +kernel)).append (Grid.certified768.psi.slice (i:=81) (m:=1) (by decide +kernel))))
private def q445xRead34 : Source := (((Grid.aux768.psi.slice 136 1).append 1 (Grid.aux256.psi.slice 162 1)).append 2 ((Grid.aux512.psi.pull 3 0x2c160b0).append 3 (Grid.aux768.psi.slice 82 1)))
private theorem q445xRead34Ok : q445xRead34.Valid 6 Sample.psi :=
  (((Grid.certified768.psi.slice (i:=136) (m:=1) (by decide +kernel)).append (Grid.certified256.psi.slice (i:=162) (m:=1) (by decide +kernel))).append ((Grid.certified512.psi.short 3 0x2c160b0 (by decide +kernel)).append (Grid.certified768.psi.slice (i:=82) (m:=1) (by decide +kernel))))
private def q445xRead35 : Source := (((Grid.aux512.psi.slice 150 1).append 1 (Grid.aux256.psi.pull 4 0x71389c42e)).append 5 (Grid.aux512.psi.slice 150 1))
private theorem q445xRead35Ok : q445xRead35.Valid 6 Sample.psi :=
  (((Grid.certified512.psi.slice (i:=150) (m:=1) (by decide +kernel)).append (Grid.certified256.psi.short 4 0x71389c42e (by decide +kernel))).append (Grid.certified512.psi.slice (i:=150) (m:=1) (by decide +kernel)))
private def q445xRead36 : Source := (((Grid.aux1024.psi.slice 156 1).append 1 (Grid.aux512.psi.slice 39 1)).append 2 ((Grid.aux768.psi.pull 3 0x28140a0).append 3 (Grid.aux1024.psi.slice 30 1)))
private theorem q445xRead36Ok : q445xRead36.Valid 6 Sample.psi :=
  (((Grid.certified1024.psi.slice (i:=156) (m:=1) (by decide +kernel)).append (Grid.certified512.psi.slice (i:=39) (m:=1) (by decide +kernel))).append ((Grid.certified768.psi.short 3 0x28140a0 (by decide +kernel)).append (Grid.certified1024.psi.slice (i:=30) (m:=1) (by decide +kernel))))
private def q445xRead37 : Source := (((Grid.page512.discount.slice 150 1).append 1 (Grid.page0.discount.pull 4 0xf178bc52e)).append 5 (Grid.page512.discount.slice 150 1))
private theorem q445xRead37Ok : q445xRead37.Valid 6 Sample.v :=
  (((Grid.verified512.1.slice (i:=150) (m:=1) (by decide +kernel)).append (Grid.verified0.1.pullFull 4 0xf178bc52e)).append (Grid.verified512.1.slice (i:=150) (m:=1) (by decide +kernel)))
private def q445xRead38 : Source := (((Grid.page1024.discount.slice 155 1).append 1 (Grid.page512.discount.pull 4 0xcfe7f3e26)).append 5 (Grid.page1024.discount.slice 29 1))
private theorem q445xRead38Ok : q445xRead38.Valid 6 Sample.v :=
  (((Grid.verified1024.1.slice (i:=155) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 4 0xcfe7f3e26)).append (Grid.verified1024.1.slice (i:=29) (m:=1) (by decide +kernel)))
private def q445xRead39 : Source := (((Grid.page512.discount.slice 362 1).append 1 (Grid.page0.discount.slice 511 1)).append 2 (Grid.page512.discount.pull 4 0xc3b4196c6))
private theorem q445xRead39Ok : q445xRead39.Valid 6 Sample.v :=
  (((Grid.verified512.1.slice (i:=362) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=511) (m:=1) (by decide +kernel))).append (Grid.verified512.1.pullFull 4 0xc3b4196c6))
private def q445xRead40 : Source := (((Grid.page1024.discount.slice 495 1).append 1 (Grid.page512.discount.slice 370 1)).append 2 (Grid.page1024.discount.pull 4 0xce44e1904))
private theorem q445xRead40Ok : q445xRead40.Valid 6 Sample.v :=
  (((Grid.verified1024.1.slice (i:=495) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=370) (m:=1) (by decide +kernel))).append (Grid.verified1024.1.pullFull 4 0xce44e1904))
def q445xInput : Cubes := ⟨⟨⟨packedWord(6,39,288233777765810176,0x3c0000000060000000009000000000c000000000c000000000000000000),true⟩,⟨packedWord(6,40,288233880845025280,0x900000000060000000004800000000300000000030000000000000000000),true⟩⟩,⟨⟨packedWord(6,0,288230409137060577,0x0),true⟩,⟨packedWord(6,0,288230422331200111,0x0),true⟩⟩,⟨⟨packedWord(6,42,288233086141857792,0xbb7c000000176f80000005dbe000000176f800000000000000002edf0000000),true⟩,⟨packedWord(6,42,288233891381116928,0xbb7c000000232740000008c9d0000002327400000000000000003a96c000000),true⟩⟩,⟨⟨packedWord(6,37,288231338224386048,0x20000000010000000008000000004000000000000000001000000000),true⟩,⟨packedWord(6,37,288231406943862784,0x20000000010000000008000000004000000000000000001000000000),true⟩⟩⟩
def q445xLeaf : LeafData := ⟨⟨⟨q445xRead2,q445xRead3⟩,⟨⟨packedWord(6,30,288230391720968192,0x800000020000000400000010000000000000000000000),true⟩,⟨q445xRead4,q445xRead5⟩⟩,⟨⟨packedWord(6,34,288232092528017408,0xec000000330000000a80000001e000000040000000000000000),true⟩,⟨q445xRead6,q445xRead7⟩⟩,⟨packedWord(6,0,288256554999991893,0x0),packedWord(6,0,288267026539304589,0x0)⟩,⟨q445xRead8,q445xRead9⟩,⟨⟨q445xRead10,⟨q445xRead11,q445xRead12⟩⟩,⟨q445xRead13,⟨q445xRead14,q445xRead15⟩⟩⟩,⟨q445xRead16,q445xRead17⟩,⟨q445xRead18,q445xRead19⟩,⟨⟨packedWord(6,31,288231476504507409,0x10b114cf3cfb55f6bc9308dd3795794e88b0664),packedWord(6,32,288231477145642421,0xbe163772096ed2e3996414b3a04b13a98226a8b)⟩,⟨packedWord(6,39,288242801926943122,0x2205ef7fc83d1d77c26c6402993b52977d0f39e52d622c5840000000000),packedWord(6,39,288247970346694921,0x2acf91ba91c422ec9d616e610e40e6a419d6372d7cfc0630c0000000000)⟩,⟨packedWord(6,38,288230536456389873,0x11d8bf4c38a22855c5d288a157174a22855c5daaff245ee0000000000),packedWord(6,38,288230579985228111,0x11b0c3d17846c30f45e11b0c3d178e1a0c3035c000000000)⟩,⟨packedWord(6,31,288231459774782753,0x5d8a246201246fe7154f4ece45c805cad2e031),true⟩,⟨packedWord(6,40,288231765987252913,0x7bf90c53fb6095c162c56095c162c56095c162c5000000000095f80c75a1),true⟩⟩⟩,⟨⟨q445xRead21,(some ⟨⟨q445xRead22,⟨q445xRead23,q445xRead24⟩⟩,⟨q445xRead11,q445xRead15⟩,⟨⟨q445xRead10,⟨q445xRead11,q445xRead12⟩⟩,⟨q445xRead13,⟨q445xRead14,q445xRead15⟩⟩⟩⟩)⟩,⟨⟨q445xRead26,q445xRead27⟩,⟨q445xRead29,q445xRead30⟩,q445xRead31,q445xRead32,⟨packedWord(6,35,288231502144142808,0x14f0357da4223cb8ccb9e5f6fe973cbedfd4db11e840),packedWord(6,35,288231507764731579,0xc21b053e331290b20a16d40575c60749c0cae87f757)⟩,⟨packedWord(6,38,288232462252195201,0xe7a5aad01eed45672558de2ddee417dcc73614301d8c5e70000000000),packedWord(6,38,288232462252986795,0xe7a5b7056eed458e3578de2e53ecd7dcc86d60301d8ecaa8000000000)⟩,⟨packedWord(6,39,288232513915782585,0x21918a9d112de2079b444599e6b5585dc55191ccbb8aa32398000000000),packedWord(6,39,288232513916613873,0x21918c709b2de20a0d8a4599ea61405dc5567620bb8aacec40000000000)⟩⟩,⟨⟨packedWord(6,38,288230536456389873,0x11d8bf4c38a22855c5d288a157174a22855c5daaff245ee0000000000),packedWord(6,38,288230579985228111,0x11b0c3d17846c30f45e11b0c3d178e1a0c3035c000000000),packedWord(6,38,288230555619104767,0xaa0055890d20fc7ca73483f1f29cd20fc7ca7c2948296a4000000000),packedWord(6,38,288230555619104768,0xaa0055890d20fc7ca73483f1f29cd20fc7ca7c2948296a4000000000)⟩,⟨packedWord(6,37,288231229761267289,0x9b96e2f7e9f7dc0bfd4fbee05fea7df702ff75e54fc488000000000),packedWord(6,37,288231322517708333,0x8a945d58a454a2eac522a517562a40ffb220e000000000),packedWord(6,37,288231276980997893,0x4947d4f3e97863cec14bc31e760a5e18f3b06d2a564886000000000),packedWord(6,37,288231276980997894,0x4947d4f3e97863cec14bc31e760a5e18f3b06d2a564886000000000)⟩,⟨packedWord(6,37,288231240554535173,0x2302b234bee6c06402f5912f2b429e8c47676c7da4ab73a000000000),packedWord(6,37,288231257418096548,0x2650d02d3ed9433b91d53f7070391cd4e3e0f0e6a71f078000000000),packedWord(6,37,288231249102472971,0x24ccda598edffa357915682a4c4a1daffdaf50b4b258164000000000),packedWord(6,37,288231249102472972,0x24ccda598edffa357915682a4c4a1daffdaf50b4b258164000000000)⟩,⟨packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩,⟨packedWord(6,37,288231214881582886,0x2da0a6acc57e27e72b7a6a11be3c46469a411bdbfc03060000000000),packedWord(6,37,288231275441961542,0x23988720bf4f17e55a0958fb0f15411aafe21f569abed80000000000),packedWord(6,37,288231245325708448,0x28f293855f678034bf09e7c66a8d43da092c93a06ae31e8000000000),packedWord(6,37,288231245325708449,0x28f293855f678034bf09e7c66a8d43da092c93a06ae31e8000000000)⟩⟩,⟨packedWord(6,38,288232462252195201,0xe7a5aad01eed45672558de2ddee417dcc73614301d8c5e70000000000),packedWord(6,39,288232513916613873,0x21918c709b2de20a0d8a4599ea61405dc5567620bb8aacec40000000000),packedWord(6,38,288232488181063925,0xfaa3d65d2ae5e9b6d348c961402897a8eb6383474d4c43cc000000000),packedWord(6,38,288232488181063926,0xfaa3d65d2ae5e9b6d348c961402897a8eb6383474d4c43cc000000000)⟩,⟨packedWord(6,43,288233912416126054,0x144d1cff9e7abbe95e5b6746730d8bf526dde9927ede2e51fb60e000000000000),packedWord(6,43,288235314585840910,0x1b2168893cac7ac4d6242975a7f0589b8bc87a21746faeca6cd81a00000000000),packedWord(6,43,288234525134713308,0x1794bd4b43137124129676597ae157fbc8d553c9dc52d020e4221d80000000000),packedWord(6,43,288234525134713309,0x1794bd4b43137124129676597ae157fbc8d553c9dc52d020e4221d80000000000)⟩,⟨⟨packedWord(6,0,288256554999991893,0x0),packedWord(6,0,288267026539304589,0x0),packedWord(6,0,288260918141372139,0x0),packedWord(6,0,288260918141372140,0x0)⟩,⟨packedWord(6,43,288231475663339520,0x2607eb45c1acf343271fcd8d5e46a481efbb50b59074000000000023759c8c466),packedWord(6,43,288231475663339520,0x370ff56ea51ff89672d137e56223ee3d59bfc09428a4000000000037dd19cad0e),packedWord(6,43,288231475663339520,0x2dc4d28ed1f63726bb0852b23b36663753ed5e6ba3c000000000002c602a871dc),packedWord(6,43,288231475663339520,0x2dc4d28ed1fe3726bb0853b23b36663773ed5e6ba3c400000000002c602a871dd)⟩,packedWord(6,43,288233912416126054,0x144d1cff9e7abbe95e5b6746730d8bf526dde9927ede2e51fb60e000000000000),packedWord(6,43,288235314585840910,0x1b2168893cac7ac4d6242975a7f0589b8bc87a21746faeca6cd81a00000000000)⟩⟩,(some ⟨⟨⟨q445xRead33,q445xRead34⟩,⟨q445xRead11,q445xRead15⟩,⟨⟨q445xRead10,⟨q445xRead11,q445xRead12⟩⟩,⟨q445xRead13,⟨q445xRead14,q445xRead15⟩⟩⟩,⟨q445xRead35,q445xRead36⟩,⟨packedWord(6,37,288231324886586303,0x7290d325073351445b399a8a22d9ccd45116e49adcb038000000000),packedWord(6,36,288231389097540367,0x55ccce8a655ccce8a655ccce8a6acea93f57000000000)⟩⟩,⟨packedWord(6,38,288232377291099948,0xf36db6e04342c9b7058a1fa0d3299c98b439035770c81850000000000),packedWord(6,39,288232476657431561,0x22cb622dd7b1194b420e4bc1d800c4699437de54f2ec23d5e0000000000),packedWord(6,39,288232425770642867,0x20848aaa6332b9ed75844e869abf546e3c548604cf2af740a8000000000),packedWord(6,39,288232425770642868,0x20848aaa6332b9ed75844e869abf546e3c548604cf2af740a8000000000)⟩⟩)⟩
theorem q445xLeafValid : q445xLeaf.Valid 6 := ⟨⟨⟨q445xRead2Ok,q445xRead3Ok⟩,⟨q445xRead4Ok,q445xRead5Ok⟩,⟨q445xRead6Ok,q445xRead7Ok⟩,⟨q445xRead8Ok,q445xRead9Ok⟩,⟨⟨q445xRead10Ok,⟨q445xRead11Ok,q445xRead12Ok⟩⟩,⟨q445xRead13Ok,⟨q445xRead14Ok,q445xRead15Ok⟩⟩⟩,⟨q445xRead16Ok,q445xRead17Ok⟩,⟨q445xRead18Ok,q445xRead19Ok⟩⟩,⟨⟨q445xRead21Ok,(by intro t ht; cases ht; exact ⟨⟨q445xRead22Ok,⟨q445xRead23Ok,q445xRead24Ok⟩⟩,⟨q445xRead11Ok,q445xRead15Ok⟩,⟨⟨q445xRead10Ok,⟨q445xRead11Ok,q445xRead12Ok⟩⟩,⟨q445xRead13Ok,⟨q445xRead14Ok,q445xRead15Ok⟩⟩⟩⟩)⟩,⟨⟨q445xRead26Ok,q445xRead27Ok⟩,⟨q445xRead29Ok,q445xRead30Ok⟩,q445xRead31Ok,q445xRead32Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q445xRead33Ok,q445xRead34Ok⟩,⟨q445xRead11Ok,q445xRead15Ok⟩,⟨⟨q445xRead10Ok,⟨q445xRead11Ok,q445xRead12Ok⟩⟩,⟨q445xRead13Ok,⟨q445xRead14Ok,q445xRead15Ok⟩⟩⟩,⟨q445xRead35Ok,q445xRead36Ok⟩⟩)⟩
def q445xPay : BasicRead := ⟨⟨q445xRead37,q445xRead38⟩,⟨q445xRead39,q445xRead40⟩,(.right ⟨packedWord(6,42,288236168351598382,0x89d0350e735c4533bab6d5163eeeda40d067dbf1b71144759d2900000000000),packedWord(6,42,288236883322087871,0xd9b16578dedf85b8d5b585ac29c5bf34e86a61383143e273f271c0000000000)⟩ ⟨⟨packedWord(6,38,288232462252195201,0xe7a5aad01eed45672558de2ddee417dcc73614301d8c5e70000000000),packedWord(6,39,288232513916613873,0x21918c709b2de20a0d8a4599ea61405dc5567620bb8aacec40000000000)⟩,⟨packedWord(6,36,288230430022879677,0x3d9c531b24384918b24a048249ac69ede1bf1e9a129f0),packedWord(6,37,288230472774571711,0x5226ffa072e5d7fecc9a13f1f7274b23cb6ee09872fc62)⟩⟩),⟨packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩,⟨packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩⟩
theorem q445xPayValid : q445xPay.Valid 6 := ⟨⟨q445xRead37Ok,q445xRead38Ok⟩,⟨q445xRead39Ok,q445xRead40Ok⟩⟩
theorem q445xCheck : Mixed.ExactPayment.basic q445xLeaf 6 pMiddleFour .long q445xInput q445xPay = true := by decide +kernel
theorem q445xDone  : Solved pMiddleFour .long 1 6 q445xInput := Mixed.ExactPayment.basic_sound q445xLeafValid q445xPayValid q445xCheck
end FreeOrder.FullInfo.Packed.GenFourLong
