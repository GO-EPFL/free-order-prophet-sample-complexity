import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.MiddleTwo
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenTwoLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q179xRead1 : Source := ((Grid.page19968.discount.pull 4 0x30000).append 4 (Grid.page20480.discount.pull 2 0x20100))
private theorem q179xRead1Ok : q179xRead1.Valid 6 Sample.v :=
  ((Grid.verified19968.1.pullFull 4 0x30000).append (Grid.verified20480.1.pullFull 2 0x20100))
private def q179xRead2 : Source := (((Grid.page19968.discount.slice 384 1).append 1 (Grid.page20480.discount.slice 256 1)).append 2 ((Grid.page19968.discount.pull 2 0x30180).append 2 (Grid.page20992.discount.pull 2 0x10080)))
private theorem q179xRead2Ok : q179xRead2.Valid 6 Sample.v :=
  (((Grid.verified19968.1.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified20480.1.slice (i:=256) (m:=1) (by decide +kernel))).append ((Grid.verified19968.1.pullFull 2 0x30180).append (Grid.verified20992.1.pullFull 2 0x10080)))
private def q179xRead3 : Source := (Grid.page0.discount.pull 6 0x30180c0603018)
private theorem q179xRead3Ok : q179xRead3.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x30180c0603018)
private def q179xRead4 : Source := (Grid.page0.discount.pull 6 0x32190c8643219)
private theorem q179xRead4Ok : q179xRead4.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x32190c8643219)
private def q179xRead5 : Source := (((Grid.page8192.discount.slice 269 2).append 2 (Grid.page8704.discount.slice 29 1)).append 3 ((Grid.page8192.discount.pull 2 0x21f0d).append 2 (Grid.page8704.discount.slice 32 1)))
private theorem q179xRead5Ok : q179xRead5.Valid 6 Sample.v :=
  (((Grid.verified8192.1.slice (i:=269) (m:=2) (by decide +kernel)).append (Grid.verified8704.1.slice (i:=29) (m:=1) (by decide +kernel))).append ((Grid.verified8192.1.pullFull 2 0x21f0d).append (Grid.verified8704.1.slice (i:=32) (m:=1) (by decide +kernel))))
private def q179xRead6 : Source := (((Grid.page8192.discount.slice 270 2).append 2 (Grid.page8704.discount.slice 30 1)).append 3 ((Grid.page8192.discount.pull 2 0x2210e).append 2 (Grid.page8704.discount.slice 33 1)))
private theorem q179xRead6Ok : q179xRead6.Valid 6 Sample.v :=
  (((Grid.verified8192.1.slice (i:=270) (m:=2) (by decide +kernel)).append (Grid.verified8704.1.slice (i:=30) (m:=1) (by decide +kernel))).append ((Grid.verified8192.1.pullFull 2 0x2210e).append (Grid.verified8704.1.slice (i:=33) (m:=1) (by decide +kernel))))
private def q179xRead7 : Source := ((Grid.page17920.discount.append 512 Grid.page18432.discount).append 1024 (Grid.page17408.discount.append 512 Grid.page18944.discount))
private theorem q179xRead7Ok : q179xRead7.Valid 2048 Sample.v := ((Grid.verified17920.1.append Grid.verified18432.1).append (Grid.verified17408.1.append Grid.verified18944.1))
private def q179xRead8 : Source := (q179xRead7.block 6 0x63606be003e05e6027e00fe)
private theorem q179xRead8Ok : q179xRead8.Valid 6 Sample.v := (q179xRead7Ok.block (m:=6) (code:=0x63606be003e05e6027e00fe) (by decide +kernel))
private def q179xRead9 : Source := ((Grid.page18944.discount.append 512 Grid.page19456.discount).append 1024 (Grid.page18432.discount.append 512 Grid.page19968.discount))
private theorem q179xRead9Ok : q179xRead9.Valid 2048 Sample.v := ((Grid.verified18944.1.append Grid.verified19456.1).append (Grid.verified18432.1.append Grid.verified19968.1))
private def q179xRead10 : Source := (q179xRead9.block 6 0x3ce065e003e05ae024e00ce)
private theorem q179xRead10Ok : q179xRead10.Valid 6 Sample.v := (q179xRead9Ok.block (m:=6) (code:=0x3ce065e003e05ae024e00ce) (by decide +kernel))
private def q179xRead11 : Source := (((Grid.aux1024.phi.pull 2 0x162b1).append 2 (Grid.aux1280.phi.pull 2 0x82d1)).append 4 (Grid.aux1024.phi.pull 2 0x16221))
private theorem q179xRead11Ok : q179xRead11.Valid 6 Sample.phi :=
  (((Grid.certified1024.phi.short 2 0x162b1 (by decide +kernel)).append (Grid.certified1280.phi.short 2 0x82d1 (by decide +kernel))).append (Grid.certified1024.phi.short 2 0x16221 (by decide +kernel)))
private def q179xRead12 : Source := (((Grid.aux1024.dphi.pull 2 0x162b1).append 2 (Grid.aux1280.dphi.pull 2 0x82d1)).append 4 (Grid.aux1024.dphi.pull 2 0x16221))
private theorem q179xRead12Ok : q179xRead12.Valid 6 Sample.dphi :=
  (((Grid.certified1024.dphi.short 2 0x162b1 (by decide +kernel)).append (Grid.certified1280.dphi.short 2 0x82d1 (by decide +kernel))).append (Grid.certified1024.dphi.short 2 0x16221 (by decide +kernel)))
private def q179xRead13 : Source := (((Grid.aux1024.dphi.pull 2 0x164b2).append 2 (Grid.aux1280.dphi.pull 2 0x84d2)).append 4 (Grid.aux1024.dphi.pull 2 0x16422))
private theorem q179xRead13Ok : q179xRead13.Valid 6 Sample.dphi :=
  (((Grid.certified1024.dphi.short 2 0x164b2 (by decide +kernel)).append (Grid.certified1280.dphi.short 2 0x84d2 (by decide +kernel))).append (Grid.certified1024.dphi.short 2 0x16422 (by decide +kernel)))
private def q179xRead14 : Source := (((Grid.aux1792.phi.pull 2 0x201).append 2 (Grid.aux2048.phi.slice 25 1)).append 3 ((Grid.aux1792.phi.slice 193 1).append 1 (Grid.aux1536.phi.pull 2 0x19241)))
private theorem q179xRead14Ok : q179xRead14.Valid 6 Sample.phi :=
  (((Grid.certified1792.phi.short 2 0x201 (by decide +kernel)).append (Grid.certified2048.phi.slice (i:=25) (m:=1) (by decide +kernel))).append ((Grid.certified1792.phi.slice (i:=193) (m:=1) (by decide +kernel)).append (Grid.certified1536.phi.short 2 0x19241 (by decide +kernel))))
private def q179xRead15 : Source := (((Grid.aux1792.dphi.pull 2 0x201).append 2 (Grid.aux2048.dphi.slice 25 1)).append 3 ((Grid.aux1792.dphi.slice 193 1).append 1 (Grid.aux1536.dphi.pull 2 0x19241)))
private theorem q179xRead15Ok : q179xRead15.Valid 6 Sample.dphi :=
  (((Grid.certified1792.dphi.short 2 0x201 (by decide +kernel)).append (Grid.certified2048.dphi.slice (i:=25) (m:=1) (by decide +kernel))).append ((Grid.certified1792.dphi.slice (i:=193) (m:=1) (by decide +kernel)).append (Grid.certified1536.dphi.short 2 0x19241 (by decide +kernel))))
private def q179xRead16 : Source := (((Grid.aux1792.dphi.pull 2 0x402).append 2 (Grid.aux2048.dphi.slice 26 1)).append 3 ((Grid.aux1792.dphi.slice 194 1).append 1 (Grid.aux1536.dphi.pull 2 0x19442)))
private theorem q179xRead16Ok : q179xRead16.Valid 6 Sample.dphi :=
  (((Grid.certified1792.dphi.short 2 0x402 (by decide +kernel)).append (Grid.certified2048.dphi.slice (i:=26) (m:=1) (by decide +kernel))).append ((Grid.certified1792.dphi.slice (i:=194) (m:=1) (by decide +kernel)).append (Grid.certified1536.dphi.short 2 0x19442 (by decide +kernel))))
private def q179xRead17 : Source := (((Grid.aux1024.sinc.pull 2 0x162b1).append 2 (Grid.aux1280.sinc.pull 2 0x82d1)).append 4 (Grid.aux1024.sinc.pull 2 0x16221))
private theorem q179xRead17Ok : q179xRead17.Valid 6 Sample.sinc :=
  (((Grid.certified1024.sinc.short 2 0x162b1 (by decide +kernel)).append (Grid.certified1280.sinc.short 2 0x82d1 (by decide +kernel))).append (Grid.certified1024.sinc.short 2 0x16221 (by decide +kernel)))
private def q179xRead18 : Source := (((Grid.aux1792.sinc.pull 2 0x402).append 2 (Grid.aux2048.sinc.slice 26 1)).append 3 ((Grid.aux1792.sinc.slice 194 1).append 1 (Grid.aux1536.sinc.pull 2 0x19442)))
private theorem q179xRead18Ok : q179xRead18.Valid 6 Sample.sinc :=
  (((Grid.certified1792.sinc.short 2 0x402 (by decide +kernel)).append (Grid.certified2048.sinc.slice (i:=26) (m:=1) (by decide +kernel))).append ((Grid.certified1792.sinc.slice (i:=194) (m:=1) (by decide +kernel)).append (Grid.certified1536.sinc.short 2 0x19442 (by decide +kernel))))
private def q179xRead19 : Source := (((Grid.aux1024.th.pull 2 0x162b1).append 2 (Grid.aux1280.th.pull 2 0x82d1)).append 4 (Grid.aux1024.th.pull 2 0x16221))
private theorem q179xRead19Ok : q179xRead19.Valid 6 Sample.th :=
  (((Grid.certified1024.th.short 2 0x162b1 (by decide +kernel)).append (Grid.certified1280.th.short 2 0x82d1 (by decide +kernel))).append (Grid.certified1024.th.short 2 0x16221 (by decide +kernel)))
private def q179xRead20 : Source := (((Grid.aux1792.th.pull 2 0x402).append 2 (Grid.aux2048.th.slice 26 1)).append 3 ((Grid.aux1792.th.slice 194 1).append 1 (Grid.aux1536.th.pull 2 0x19442)))
private theorem q179xRead20Ok : q179xRead20.Valid 6 Sample.th :=
  (((Grid.certified1792.th.short 2 0x402 (by decide +kernel)).append (Grid.certified2048.th.slice (i:=26) (m:=1) (by decide +kernel))).append ((Grid.certified1792.th.slice (i:=194) (m:=1) (by decide +kernel)).append (Grid.certified1536.th.short 2 0x19442 (by decide +kernel))))
private def q179xRead21 : Source := (((Grid.page19968.discount.slice 192 1).append 1 (Grid.page20480.discount.slice 64 1)).append 2 ((Grid.page19968.discount.pull 2 0x180c0).append 2 (Grid.page20480.discount.pull 2 0x381c0)))
private theorem q179xRead21Ok : q179xRead21.Valid 6 Sample.v :=
  (((Grid.verified19968.1.slice (i:=192) (m:=1) (by decide +kernel)).append (Grid.verified20480.1.slice (i:=64) (m:=1) (by decide +kernel))).append ((Grid.verified19968.1.pullFull 2 0x180c0).append (Grid.verified20480.1.pullFull 2 0x381c0)))
private def q179xRead22 : Source := (((Grid.aux1280.phi.pull 2 0x19acd).append 2 (Grid.aux1536.phi.pull 2 0xeae9)).append 4 (Grid.aux1280.phi.pull 2 0x16225))
private theorem q179xRead22Ok : q179xRead22.Valid 6 Sample.phi :=
  (((Grid.certified1280.phi.short 2 0x19acd (by decide +kernel)).append (Grid.certified1536.phi.short 2 0xeae9 (by decide +kernel))).append (Grid.certified1280.phi.short 2 0x16225 (by decide +kernel)))
private def q179xRead23 : Source := (((Grid.aux1280.dphi.pull 2 0x19acd).append 2 (Grid.aux1536.dphi.pull 2 0xeae9)).append 4 (Grid.aux1280.dphi.pull 2 0x16225))
private theorem q179xRead23Ok : q179xRead23.Valid 6 Sample.dphi :=
  (((Grid.certified1280.dphi.short 2 0x19acd (by decide +kernel)).append (Grid.certified1536.dphi.short 2 0xeae9 (by decide +kernel))).append (Grid.certified1280.dphi.short 2 0x16225 (by decide +kernel)))
private def q179xRead24 : Source := (((Grid.aux1280.dphi.pull 2 0x19cce).append 2 (Grid.aux1536.dphi.pull 2 0xecea)).append 4 (Grid.aux1280.dphi.pull 2 0x16426))
private theorem q179xRead24Ok : q179xRead24.Valid 6 Sample.dphi :=
  (((Grid.certified1280.dphi.short 2 0x19cce (by decide +kernel)).append (Grid.certified1536.dphi.short 2 0xecea (by decide +kernel))).append (Grid.certified1280.dphi.short 2 0x16426 (by decide +kernel)))
private def q179xRead25 : Source := ((Grid.page19968.price.pull 4 0x30000).append 4 (Grid.page20480.price.pull 2 0x20100))
private theorem q179xRead25Ok : q179xRead25.Valid 6 Sample.U :=
  ((Grid.verified19968.2.pullFull 4 0x30000).append (Grid.verified20480.2.pullFull 2 0x20100))
private def q179xRead26 : Source := (((Grid.page19968.price.slice 385 1).append 1 (Grid.page20480.price.slice 257 1)).append 2 ((Grid.page19968.price.pull 2 0x30381).append 2 (Grid.page20992.price.pull 2 0x10281)))
private theorem q179xRead26Ok : q179xRead26.Valid 6 Sample.U :=
  (((Grid.verified19968.2.slice (i:=385) (m:=1) (by decide +kernel)).append (Grid.verified20480.2.slice (i:=257) (m:=1) (by decide +kernel))).append ((Grid.verified19968.2.pullFull 2 0x30381).append (Grid.verified20992.2.pullFull 2 0x10281)))
private def q179xRead27 : Source := (((Grid.page19968.price.slice 192 1).append 1 (Grid.page20480.price.slice 64 1)).append 2 ((Grid.page19968.price.pull 2 0x180c0).append 2 (Grid.page20480.price.pull 2 0x381c0)))
private theorem q179xRead27Ok : q179xRead27.Valid 6 Sample.U :=
  (((Grid.verified19968.2.slice (i:=192) (m:=1) (by decide +kernel)).append (Grid.verified20480.2.slice (i:=64) (m:=1) (by decide +kernel))).append ((Grid.verified19968.2.pullFull 2 0x180c0).append (Grid.verified20480.2.pullFull 2 0x381c0)))
private def q179xRead28 : Source := (((Grid.page19968.price.slice 193 1).append 1 (Grid.page20480.price.slice 65 1)).append 2 ((Grid.page19968.price.pull 2 0x182c1).append 2 (Grid.page20480.price.pull 2 0x383c1)))
private theorem q179xRead28Ok : q179xRead28.Valid 6 Sample.U :=
  (((Grid.verified19968.2.slice (i:=193) (m:=1) (by decide +kernel)).append (Grid.verified20480.2.slice (i:=65) (m:=1) (by decide +kernel))).append ((Grid.verified19968.2.pullFull 2 0x182c1).append (Grid.verified20480.2.pullFull 2 0x383c1)))
private def q179xRead29 : Source := (Grid.page0.discount.pull 6 0xe28c401990280)
private theorem q179xRead29Ok : q179xRead29.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0xe28c401990280)
private def q179xRead30 : Source := (Grid.page0.discount.pull 6 0x4c29130884c26)
private theorem q179xRead30Ok : q179xRead30.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x4c29130884c26)
private def q179xRead31 : Source := (Grid.page1024.discount.pull 6 0x16221a0f4562b1)
private theorem q179xRead31Ok : q179xRead31.Valid 6 Sample.v :=
  (Grid.verified1024.1.pullFull 6 0x16221a0f4562b1)
private def q179xRead32 : Source := (((Grid.page1536.discount.pull 2 0x20301).append 2 (Grid.page2048.discount.slice 25 1)).append 3 (Grid.page1536.discount.pull 3 0x32483c1))
private theorem q179xRead32Ok : q179xRead32.Valid 6 Sample.v :=
  (((Grid.verified1536.1.pullFull 2 0x20301).append (Grid.verified2048.1.slice (i:=25) (m:=1) (by decide +kernel))).append (Grid.verified1536.1.pullFull 3 0x32483c1))
private def q179xRead33 : Source := (((Grid.page1536.discount.pull 4 0x6fd047439).append 4 (Grid.page1024.discount.slice 415 1)).append 5 (Grid.page1536.discount.slice 23 1))
private theorem q179xRead33Ok : q179xRead33.Valid 6 Sample.v :=
  (((Grid.verified1536.1.pullFull 4 0x6fd047439).append (Grid.verified1024.1.slice (i:=415) (m:=1) (by decide +kernel))).append (Grid.verified1536.1.slice (i:=23) (m:=1) (by decide +kernel)))
private def q179xRead34 : Source := (((Grid.page1024.discount.pull 2 0x1e2ef).append 2 (Grid.page1536.discount.slice 6 1)).append 3 (Grid.page1024.discount.pull 3 0x3c8d77e))
private theorem q179xRead34Ok : q179xRead34.Valid 6 Sample.v :=
  (((Grid.verified1024.1.pullFull 2 0x1e2ef).append (Grid.verified1536.1.slice (i:=6) (m:=1) (by decide +kernel))).append (Grid.verified1024.1.pullFull 3 0x3c8d77e))
private def q179xRead35 : Source := (((Grid.page1536.discount.slice 386 2).append 2 (Grid.page2048.discount.pull 2 0x807c)).append 4 (Grid.page1536.discount.pull 2 0x278d2))
private theorem q179xRead35Ok : q179xRead35.Valid 6 Sample.v :=
  (((Grid.verified1536.1.slice (i:=386) (m:=2) (by decide +kernel)).append (Grid.verified2048.1.pullFull 2 0x807c)).append (Grid.verified1536.1.pullFull 2 0x278d2))
private def q179xRead36 : Source := (((Grid.page1024.discount.pull 2 0x39bcd).append 2 (Grid.page1536.discount.pull 2 0xeae9)).append 4 (Grid.page1024.discount.pull 2 0x36325))
private theorem q179xRead36Ok : q179xRead36.Valid 6 Sample.v :=
  (((Grid.verified1024.1.pullFull 2 0x39bcd).append (Grid.verified1536.1.pullFull 2 0xeae9)).append (Grid.verified1024.1.pullFull 2 0x36325))
private def q179xRead37 : Source := ((Grid.page18432.discount.append 512 Grid.page18944.discount).append 1024 (Grid.page17920.discount.append 512 Grid.page19456.discount))
private theorem q179xRead37Ok : q179xRead37.Valid 2048 Sample.v := ((Grid.verified18432.1.append Grid.verified18944.1).append (Grid.verified17920.1.append Grid.verified19456.1))
private def q179xRead38 : Source := (q179xRead37.block 6 0x60e069a004a05d6027200f2)
private theorem q179xRead38Ok : q179xRead38.Valid 6 Sample.v := (q179xRead37Ok.block (m:=6) (code:=0x60e069a004a05d6027200f2) (by decide +kernel))
def q179xInput : Cubes := ⟨⟨⟨packedWord(6,38,288235736270897152,0xc00000000300000000000000000000000000006000000000000000000),true⟩,⟨packedWord(6,38,288235839350112256,0xc00000000300000000000000000000000000006000000000000000000),true⟩⟩,⟨⟨packedWord(6,0,288230389345851277,0x0),true⟩,⟨packedWord(6,32,288230391544874532,0x83126e9883126e980000000083126e9883126e98),true⟩⟩,⟨⟨packedWord(6,44,288254022362595328,0x2edf0000000000000000005dbe00000008c9d00000002edf00000002edf0000000),true⟩,⟨packedWord(6,44,288257243319631872,0x5dbe0000000000000000005dbe0000000bb7c00000002edf00000002edf0000000),true⟩⟩,⟨⟨packedWord(6,38,288231132065955840,0x400000000200000000040000000000000000004000000001000000000),true⟩,⟨packedWord(6,38,288231200785432576,0x400000000200000000040000000000000000004000000001000000000),true⟩⟩⟩
def q179xLeaf : LeafData := ⟨⟨⟨q179xRead1,q179xRead2⟩,⟨⟨packedWord(6,0,288230382594162688,0x0),true⟩,⟨q179xRead3,q179xRead4⟩⟩,⟨⟨packedWord(6,37,288232647384104960,0x22600000000200000000000000004400000000020000000000000000),true⟩,⟨q179xRead5,q179xRead6⟩⟩,⟨packedWord(6,44,288299095628449369,0x8edb6db789600000000000000000000008edb6db78960000000000000000000000),packedWord(6,0,288322002120695245,0x0)⟩,⟨q179xRead8,q179xRead10⟩,⟨⟨q179xRead11,⟨q179xRead12,q179xRead13⟩⟩,⟨q179xRead14,⟨q179xRead15,q179xRead16⟩⟩⟩,⟨q179xRead17,q179xRead18⟩,⟨q179xRead19,q179xRead20⟩,⟨⟨packedWord(6,26,288231475724535327,0x11011e40000009d82c96e7f57844a87360bdd11),packedWord(6,27,288231475759633122,0x325e7480000008ab199531a2018eea086b6ec0e7)⟩,⟨packedWord(6,43,288264416271840964,0x242660d178a817fec9b2f1000000000011a73bc985e80669c7a4c5804793faf18),packedWord(6,37,288275870644852252,0x302064eb2fae452cb041d21e9ed500000000020049465ac72dc9b965)⟩,⟨packedWord(6,34,288230406564177826,0x57a4f54f7654529b057a4f54f400000000918a4727a46291c9e),packedWord(6,34,288230412445891808,0x81ac551cf7404ed8739e551d840000000081ac551ce06b15473)⟩,⟨packedWord(6,26,288231469094214899,0xc8411800000089d9cb65f8ca23b4b731b4b52c),true⟩,⟨packedWord(6,40,288234208769194598,0x647105aea60000000000638c4d30c9be24f80aaf3338651ca23338651ca2),true⟩⟩⟩,⟨⟨q179xRead21,(some ⟨⟨q179xRead22,⟨q179xRead23,q179xRead24⟩⟩,⟨q179xRead12,q179xRead16⟩,⟨⟨q179xRead11,⟨q179xRead12,q179xRead13⟩⟩,⟨q179xRead14,⟨q179xRead15,q179xRead16⟩⟩⟩⟩)⟩,⟨⟨q179xRead25,q179xRead26⟩,⟨q179xRead27,q179xRead28⟩,q179xRead29,q179xRead30,⟨packedWord(6,31,288231482036855655,0x9dc979713b92f2e12c9a9f34ee4bcb8),packedWord(6,31,288231482667268609,0xad8368875b06d10d4a8b48556c1b443)⟩,⟨packedWord(6,36,288233222081712999,0xb4eb5bc9ab4eb5bc9a0000000000000000005d1493b26000000000),packedWord(6,36,288233222083186263,0xb4eb682b0b4eb682b00000000000000000005d149a0a4000000000)⟩,⟨packedWord(6,36,288233247067816850,0xaa9cb529baa9cb529b00000000000000000057d6c7c5f000000000),packedWord(6,36,288233247069316096,0xaa9cc0ef2aa9cc0ef200000000000000000057d6cdcf8000000000)⟩⟩,⟨⟨packedWord(6,34,288230406564177826,0x57a4f54f7654529b057a4f54f400000000918a4727a46291c9e),packedWord(6,34,288230412445891808,0x81ac551cf7404ed8739e551d840000000081ac551ce06b15473),packedWord(6,34,288230409245731124,0x6994f6c337073f74d4b29cc5a0000000008b70e51ea2dc3947a),packedWord(6,34,288230409245731125,0x6994f6c337073f74d4b29cc5a0000000008b70e51ea2dc3947a)⟩,⟨packedWord(6,36,288231106168107361,0x9ca28bab8e12ff2e5327435f50e0000000008131e0a428131e0a42),packedWord(6,36,288231182521241480,0xa34faa945fbcfcbca94f7ea60fb000000000a34faa945a34faa945),packedWord(6,36,288231144015139163,0xa0b4066d0eec77c53a39a9b6acb000000000917ed4e37917ed4e37),packedWord(6,36,288231144015139164,0xa0b4066d0eec77c53a39a9b6acb000000000917ed4e37917ed4e37)⟩,⟨packedWord(6,33,288231427500455908,0x3b1b4e8c3d8da746100000000000000001ed3a78d800000000),packedWord(6,33,288231431637959734,0x3634ddf1bb1a6ef8d00000000000000001c47a6dcc00000000),packedWord(6,33,288231429613624677,0x389bb1ec1c4dd8f6000000000000000001d8743eac00000000),packedWord(6,33,288231429613624678,0x389bb1ec1c4dd8f6000000000000000001d8743eac00000000)⟩,⟨packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩,⟨packedWord(6,37,288231237814963290,0x1c600ef3dd51634ddb23a4f042d18000000001cec5b500eb2298bd6c),packedWord(6,37,288231284387277111,0x19ddce1abb04dd17e101cf20615a800000000147c8fe35475cc1109b),packedWord(6,37,288231261390310918,0x1b286558a72b2f8af4d2b9fb9fb280000000018b5bce1ec94061f315),packedWord(6,37,288231261390310919,0x1b286558a72b2f8af4d2b9fb9fb280000000018b5bce1ec94061f315)⟩⟩,⟨packedWord(6,36,288233222081712999,0xb4eb5bc9ab4eb5bc9a0000000000000000005d1493b26000000000),packedWord(6,36,288233247069316096,0xaa9cc0ef2aa9cc0ef200000000000000000057d6cdcf8000000000),packedWord(6,36,288233234754206031,0xafb8d4f19afb8d4f190000000000000000005a70408ce000000000),packedWord(6,36,288233234754206032,0xafb8d4f19afb8d4f190000000000000000005a70408ce000000000)⟩,⟨packedWord(6,42,288234359398431025,0x65e74a319ded7b6cfb3402cd72567a300000000000689138ce31529d7fc47a6),packedWord(6,42,288235596959544688,0x968fd58f52351dc15c64e208821eea6400000000006de49d9614d23745f5ef4),packedWord(6,42,288234918627913731,0x7ad03541c07138b363ed6284ce40dca000000000006c198437cf92b0e88d64f),packedWord(6,42,288234918627913732,0x7ad03541c07138b363ed6284ce40dca000000000006c198437cf92b0e88d64f)⟩,⟨⟨packedWord(6,44,288299095628449369,0x8edb6db789600000000000000000000008edb6db78960000000000000000000000),packedWord(6,0,288322002120695245,0x0),packedWord(6,43,288308912696557295,0x2bf4bf4c34280000000000000000000015fa5fa61a14000000000000000000000),packedWord(6,43,288308912696557296,0x2bf4bf4c34280000000000000000000015fa5fa61a14000000000000000000000)⟩,⟨packedWord(6,0,288231475663339520,0x0),packedWord(6,0,288231475663339520,0x0),packedWord(6,0,288231475663339520,0x0),packedWord(6,0,288231475663339520,0x0)⟩,packedWord(6,42,288234359398431025,0x65e74a319ded7b6cfb3402cd72567a300000000000689138ce31529d7fc47a6),packedWord(6,42,288235596959544688,0x968fd58f52351dc15c64e208821eea6400000000006de49d9614d23745f5ef4)⟩⟩,none⟩
theorem q179xLeafValid : q179xLeaf.Valid 6 := ⟨⟨⟨q179xRead1Ok,q179xRead2Ok⟩,⟨q179xRead3Ok,q179xRead4Ok⟩,⟨q179xRead5Ok,q179xRead6Ok⟩,⟨q179xRead8Ok,q179xRead10Ok⟩,⟨⟨q179xRead11Ok,⟨q179xRead12Ok,q179xRead13Ok⟩⟩,⟨q179xRead14Ok,⟨q179xRead15Ok,q179xRead16Ok⟩⟩⟩,⟨q179xRead17Ok,q179xRead18Ok⟩,⟨q179xRead19Ok,q179xRead20Ok⟩⟩,⟨⟨q179xRead21Ok,(by intro t ht; cases ht; exact ⟨⟨q179xRead22Ok,⟨q179xRead23Ok,q179xRead24Ok⟩⟩,⟨q179xRead12Ok,q179xRead16Ok⟩,⟨⟨q179xRead11Ok,⟨q179xRead12Ok,q179xRead13Ok⟩⟩,⟨q179xRead14Ok,⟨q179xRead15Ok,q179xRead16Ok⟩⟩⟩⟩)⟩,⟨⟨q179xRead25Ok,q179xRead26Ok⟩,⟨q179xRead27Ok,q179xRead28Ok⟩,q179xRead29Ok,q179xRead30Ok⟩⟩,(by intro t ht; cases ht)⟩
def q179xPay : RefinedRead := ⟨⟨q179xRead31,q179xRead32⟩,⟨q179xRead33,⟨q179xRead34,q179xRead35⟩,⟨q179xRead34,q179xRead35⟩⟩,⟨q179xRead36,⟨q179xRead31,q179xRead32⟩,⟨q179xRead31,q179xRead32⟩⟩,(.left ⟨q179xRead38,⟨q179xRead8,q179xRead10⟩,⟨q179xRead8,q179xRead10⟩⟩ ⟨packedWord(6,34,288230602312563166,0x1946328b000000000c31cb5c377e51b6945eab19dfa9c76d13d),packedWord(6,35,288230613739328257,0x34e19ee000000000077317e6f701f5b6068e62eb48a3114ae1f2),packedWord(6,34,288230607730377765,0x19cebc94c00000000d75ffce37be95901f68405b2f6d3261bfd),packedWord(6,34,288230607730377766,0x19cebc94c00000000d75ffce37be95901f68405b2f6d3261bfd)⟩ ⟨⟨packedWord(6,39,288231867174029760,0x1ad9410a5deb09f58bc553e35bec800000000001a6a7c7ba3b1df7d3dba),packedWord(6,39,288232122992265032,0x1e19842a777cc89879a264e22114e20000000001cefc848dd380dfa4e53),packedWord(6,39,288231984977257786,0x1c64ac244a733b8f12825b9e32b3cc0000000001ba55ca74b34cda11418),packedWord(6,39,288231984977257787,0x1c64ac244a733b8f12825b9e32b3cc0000000001ba55ca74b34cda11418)⟩,⟨packedWord(6,38,288230757828267936,0x5883d558b40000000005c8d47c252dca5f00995703cea2e553c0d7325),packedWord(6,38,288230889544075547,0x6136c6eb680000000006d036eb19b3b51ffe0e5bf4f5fc517502582c3),packedWord(6,38,288230813994709113,0x5d6cd101e400000000064756165070d15a52255a786e129d66922b639),packedWord(6,38,288230813994709114,0x5d6cd101e400000000064756165070d15a52255a786e129d66922b639)⟩⟩ ⟨⟨packedWord(6,40,288232116767896198,0x49b461d41b856bc3f2e438ba54534b00000000004849e59e4343968e845e),packedWord(6,39,288232554754511853,0x218093b1d0750ce6c9ea6ecc4f273c0000000001f29d251c2bb9c128aad),packedWord(6,39,288232311287925517,0x23df2281bfffc87a6ab871a302d1d4000000000227b43a601c10c446927),packedWord(6,39,288232311287925518,0x23df2281bfffc87a6ab871a302d1d4000000000227b43a601c10c446927)⟩,⟨packedWord(6,38,288230677197918498,0x368aa8870000000000038d71a74de0b7caf7a136ba4e8d7cd451b2890),packedWord(6,38,288230783791920080,0x60e21b0e400000000007328c833efb1785c7235b00ce01717937bc78b),packedWord(6,38,288230722478481460,0x46d21f0cd80000000004e8a73c096aab4d10bb44ee08bf2513bc2a318),packedWord(6,38,288230722478481461,0x46d21f0cd80000000004e8a73c096aab4d10bb44ee08bf2513bc2a318)⟩⟩ ⟨⟨packedWord(6,39,288232391341845441,0x231d1ebee5724a9c58a1650e3dc2cc0000000002195ddbe243cfabdabdb),packedWord(6,39,288232871608113399,0x14bd0d8e2fc09fbdbaf13bcb1321f2000000000118f588fa89f404b9499),packedWord(6,39,288232605907060682,0x1d6af93f845dd6da556d54f9c9ae380000000001b2b3bacdbb11e6d8895),packedWord(6,39,288232605907060683,0x1d6af93f845dd6da556d54f9c9ae380000000001b2b3bacdbb11e6d8895)⟩,⟨packedWord(6,37,288230662597105201,0xf5da9c6cc0000000003f8899dd1ca25883e80fd5e85e767ac049813),packedWord(6,38,288230731922429116,0x454ccc2d44000000000569f918c3706017fb6a41f3b325cd16ac3f70f),packedWord(6,37,288230693518035633,0x16f10794ee00000000069749bed3f5c5efbb1d6a3295c6cb7f36e6d5),packedWord(6,37,288230693518035634,0x16f10794ee00000000069749bed3f5c5efbb1d6a3295c6cb7f36e6d5)⟩⟩),⟨⟨packedWord(6,40,288233144405862307,0x601619f8ad9291a1eef315ea68db8a00000000004d771402cc4d771402cc),packedWord(6,41,288233983658521656,0x14eb4fc6cf31d871e002e2551e085e7000000000014eb4fc6cf2a75a7e3679),packedWord(6,40,288233511053046556,0x7d49fc687bc8fd10df0028f3cf041600000000006fd286be8c6fd286be8c),packedWord(6,40,288233511053046557,0x7d49fc687bc8fd10df0028f3cf041600000000006fd286be8c6fd286be8c)⟩,⟨packedWord(6,45,288374383746238074,0x36058b84043bb02c5c2021d000000000000000000000019bee135f44800000000000),packedWord(6,45,288388537567912442,0x3b54c916beffdaa648b5f7f00000000000000000000001c46aa84c74200000000000),packedWord(6,45,288381294822108882,0x389d3d51e475c4e9ea8f23a00000000000000000000001afb2edc3c3e00000000000),packedWord(6,45,288381294822108883,0x389d3d51e475c4e9ea8f23a00000000000000000000001afb2edc3c3e00000000000)⟩⟩⟩
theorem q179xPayValid : q179xPay.Valid 6 := ⟨⟨q179xRead31Ok,q179xRead32Ok⟩,⟨q179xRead33Ok,⟨q179xRead34Ok,q179xRead35Ok⟩,⟨q179xRead34Ok,q179xRead35Ok⟩⟩,⟨q179xRead36Ok,⟨q179xRead31Ok,q179xRead32Ok⟩,⟨q179xRead31Ok,q179xRead32Ok⟩⟩,⟨q179xRead38Ok,⟨q179xRead8Ok,q179xRead10Ok⟩,⟨q179xRead8Ok,q179xRead10Ok⟩⟩⟩
theorem q179xCheck : Mixed.LeafData.refined q179xLeaf 6 pMiddleTwo .long q179xInput q179xPay = true := by decide +kernel
theorem q179xDone  : Solved pMiddleTwo .long 1 6 q179xInput := Mixed.refined q179xLeafValid q179xPayValid q179xCheck
end FreeOrder.FullInfo.Packed.GenTwoLong
