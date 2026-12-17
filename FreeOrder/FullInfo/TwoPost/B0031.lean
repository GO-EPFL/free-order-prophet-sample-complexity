import FreeOrder.FullInfo.FastPayment
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.MiddleTwo
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenTwoPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q31xRead1 : Source := (((Grid.page6144.discount.append 512 Grid.page6656.discount).append 1024 (Grid.page7680.discount.append 512 Grid.page8192.discount)).append 2048 (Grid.page18432.discount.append 512 Grid.page19968.discount))
private theorem q31xRead1Ok : q31xRead1.Valid 3072 Sample.v := (((Grid.verified6144.1.append Grid.verified6656.1).append (Grid.verified7680.1.append Grid.verified8192.1)).append (Grid.verified18432.1.append Grid.verified19968.1))
private def q31xRead2 : Source := (q31xRead1.block 8 0xa000800080007000400030001800000)
private theorem q31xRead2Ok : q31xRead2.Valid 8 Sample.v := (q31xRead1Ok.block (m:=8) (code:=0xa000800080007000400030001800000) (by decide +kernel))
private def q31xRead3 : Source := (((Grid.page6144.discount.append 512 Grid.page6656.discount).append 1024 (Grid.page7680.discount.append 512 Grid.page8192.discount)).append 2048 ((Grid.page9216.discount.append 512 Grid.page18944.discount).append 1024 (Grid.page19968.discount.append 512 Grid.page21504.discount)))
private theorem q31xRead3Ok : q31xRead3.Valid 4096 Sample.v := (((Grid.verified6144.1.append Grid.verified6656.1).append (Grid.verified7680.1.append Grid.verified8192.1)).append ((Grid.verified9216.1.append Grid.verified18944.1).append (Grid.verified19968.1.append Grid.verified21504.1)))
private def q31xRead4 : Source := (q31xRead3.block 8 0xe000c000b0008000700040003000180)
private theorem q31xRead4Ok : q31xRead4.Valid 8 Sample.v := (q31xRead3Ok.block (m:=8) (code:=0xe000c000b0008000700040003000180) (by decide +kernel))
private def q31xRead5 : Source := (Grid.page0.discount.pull 8 0xc0603000000000000)
private theorem q31xRead5Ok : q31xRead5.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0xc0603000000000000)
private def q31xRead6 : Source := (Grid.page0.discount.pull 8 0xc8643201008040201)
private theorem q31xRead6Ok : q31xRead6.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0xc8643201008040201)
private def q31xRead7 : Source := (((Grid.page5120.discount.append 512 Grid.page5632.discount).append 1024 (Grid.page6144.discount.append 512 Grid.page6656.discount)).append 2048 (Grid.page8192.discount.append 512 Grid.page7680.discount))
private theorem q31xRead7Ok : q31xRead7.Valid 3072 Sample.v := (((Grid.verified5120.1.append Grid.verified5632.1).append (Grid.verified6144.1.append Grid.verified6656.1)).append (Grid.verified8192.1.append Grid.verified7680.1))
private def q31xRead8 : Source := (q31xRead7.block 8 0xb450b3f0905068e051303510256014c)
private theorem q31xRead8Ok : q31xRead8.Valid 8 Sample.v := (q31xRead7Ok.block (m:=8) (code:=0xb450b3f0905068e051303510256014c) (by decide +kernel))
private def q31xRead9 : Source := (q31xRead7.block 8 0xb460b400906068f051403520257014d)
private theorem q31xRead9Ok : q31xRead9.Valid 8 Sample.v := (q31xRead7Ok.block (m:=8) (code:=0xb460b400906068f051403520257014d) (by decide +kernel))
private def q31xRead10 : Source := (((Grid.page5632.discount.append 512 Grid.page6144.discount).append 1024 (Grid.page7168.discount.append 512 Grid.page7680.discount)).append 2048 ((Grid.page16896.discount.append 512 Grid.page17920.discount).append 1024 Grid.page19456.discount))
private theorem q31xRead10Ok : q31xRead10.Valid 3584 Sample.v := (((Grid.verified5632.1.append Grid.verified6144.1).append (Grid.verified7168.1.append Grid.verified7680.1)).append ((Grid.verified16896.1.append Grid.verified17920.1).append Grid.verified19456.1))
private def q31xRead11 : Source := (q31xRead10.block 8 0xcbe0abe093e07be04be03be023e00be)
private theorem q31xRead11Ok : q31xRead11.Valid 8 Sample.v := (q31xRead10Ok.block (m:=8) (code:=0xcbe0abe093e07be04be03be023e00be) (by decide +kernel))
private def q31xRead12 : Source := (((Grid.page6144.discount.append 512 Grid.page6656.discount).append 1024 (Grid.page7168.discount.append 512 Grid.page8192.discount)).append 2048 ((Grid.page8704.discount.append 512 Grid.page18432.discount).append 1024 (Grid.page19456.discount.append 512 Grid.page20992.discount)))
private theorem q31xRead12Ok : q31xRead12.Valid 4096 Sample.v := (((Grid.verified6144.1.append Grid.verified6656.1).append (Grid.verified7168.1.append Grid.verified8192.1)).append ((Grid.verified8704.1.append Grid.verified18432.1).append (Grid.verified19456.1.append Grid.verified20992.1)))
private def q31xRead13 : Source := (q31xRead12.block 8 0xfce0dce0a8e09ce06ce05ce02ce014e)
private theorem q31xRead13Ok : q31xRead13.Valid 8 Sample.v := (q31xRead12Ok.block (m:=8) (code:=0xfce0dce0a8e09ce06ce05ce02ce014e) (by decide +kernel))
private def q31xRead14 : Source := (((Grid.aux0.phi.pull 5 0x31188c46231).append 5 (Grid.aux512.phi.slice 113 1)).append 6 (Grid.aux0.phi.pull 2 0x6231))
private theorem q31xRead14Ok : q31xRead14.Valid 8 Sample.phi :=
  (((Grid.certified0.phi.short 5 0x31188c46231 (by decide +kernel)).append (Grid.certified512.phi.slice (i:=113) (m:=1) (by decide +kernel))).append (Grid.certified0.phi.short 2 0x6231 (by decide +kernel)))
private def q31xRead15 : Source := (((Grid.aux0.dphi.pull 5 0x31188c46231).append 5 (Grid.aux512.dphi.slice 113 1)).append 6 (Grid.aux0.dphi.pull 2 0x6231))
private theorem q31xRead15Ok : q31xRead15.Valid 8 Sample.dphi :=
  (((Grid.certified0.dphi.short 5 0x31188c46231 (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=113) (m:=1) (by decide +kernel))).append (Grid.certified0.dphi.short 2 0x6231 (by decide +kernel)))
private def q31xRead16 : Source := (((Grid.aux0.dphi.pull 5 0x32190c86432).append 5 (Grid.aux512.dphi.slice 114 1)).append 6 (Grid.aux0.dphi.pull 2 0x6432))
private theorem q31xRead16Ok : q31xRead16.Valid 8 Sample.dphi :=
  (((Grid.certified0.dphi.short 5 0x32190c86432 (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=114) (m:=1) (by decide +kernel))).append (Grid.certified0.dphi.short 2 0x6432 (by decide +kernel)))
private def q31xRead17 : Source := (((Grid.aux256.phi.pull 5 0x41209048241).append 5 (Grid.aux1024.phi.slice 193 1)).append 6 (Grid.aux256.phi.pull 2 0x8241))
private theorem q31xRead17Ok : q31xRead17.Valid 8 Sample.phi :=
  (((Grid.certified256.phi.short 5 0x41209048241 (by decide +kernel)).append (Grid.certified1024.phi.slice (i:=193) (m:=1) (by decide +kernel))).append (Grid.certified256.phi.short 2 0x8241 (by decide +kernel)))
private def q31xRead18 : Source := (((Grid.aux256.dphi.pull 5 0x41209048241).append 5 (Grid.aux1024.dphi.slice 193 1)).append 6 (Grid.aux256.dphi.pull 2 0x8241))
private theorem q31xRead18Ok : q31xRead18.Valid 8 Sample.dphi :=
  (((Grid.certified256.dphi.short 5 0x41209048241 (by decide +kernel)).append (Grid.certified1024.dphi.slice (i:=193) (m:=1) (by decide +kernel))).append (Grid.certified256.dphi.short 2 0x8241 (by decide +kernel)))
private def q31xRead19 : Source := (((Grid.aux256.dphi.pull 5 0x42211088442).append 5 (Grid.aux1024.dphi.slice 194 1)).append 6 (Grid.aux256.dphi.pull 2 0x8442))
private theorem q31xRead19Ok : q31xRead19.Valid 8 Sample.dphi :=
  (((Grid.certified256.dphi.short 5 0x42211088442 (by decide +kernel)).append (Grid.certified1024.dphi.slice (i:=194) (m:=1) (by decide +kernel))).append (Grid.certified256.dphi.short 2 0x8442 (by decide +kernel)))
private def q31xRead20 : Source := (((Grid.aux0.sinc.pull 5 0x31188c46231).append 5 (Grid.aux512.sinc.slice 113 1)).append 6 (Grid.aux0.sinc.pull 2 0x6231))
private theorem q31xRead20Ok : q31xRead20.Valid 8 Sample.sinc :=
  (((Grid.certified0.sinc.short 5 0x31188c46231 (by decide +kernel)).append (Grid.certified512.sinc.slice (i:=113) (m:=1) (by decide +kernel))).append (Grid.certified0.sinc.short 2 0x6231 (by decide +kernel)))
private def q31xRead21 : Source := (((Grid.aux256.sinc.pull 5 0x42211088442).append 5 (Grid.aux1024.sinc.slice 194 1)).append 6 (Grid.aux256.sinc.pull 2 0x8442))
private theorem q31xRead21Ok : q31xRead21.Valid 8 Sample.sinc :=
  (((Grid.certified256.sinc.short 5 0x42211088442 (by decide +kernel)).append (Grid.certified1024.sinc.slice (i:=194) (m:=1) (by decide +kernel))).append (Grid.certified256.sinc.short 2 0x8442 (by decide +kernel)))
private def q31xRead22 : Source := (((Grid.aux0.th.pull 5 0x31188c46231).append 5 (Grid.aux512.th.slice 113 1)).append 6 (Grid.aux0.th.pull 2 0x6231))
private theorem q31xRead22Ok : q31xRead22.Valid 8 Sample.th :=
  (((Grid.certified0.th.short 5 0x31188c46231 (by decide +kernel)).append (Grid.certified512.th.slice (i:=113) (m:=1) (by decide +kernel))).append (Grid.certified0.th.short 2 0x6231 (by decide +kernel)))
private def q31xRead23 : Source := (((Grid.aux256.th.pull 5 0x42211088442).append 5 (Grid.aux1024.th.slice 194 1)).append 6 (Grid.aux256.th.pull 2 0x8442))
private theorem q31xRead23Ok : q31xRead23.Valid 8 Sample.th :=
  (((Grid.certified256.th.short 5 0x42211088442 (by decide +kernel)).append (Grid.certified1024.th.slice (i:=194) (m:=1) (by decide +kernel))).append (Grid.certified256.th.short 2 0x8442 (by decide +kernel)))
private def q31xRead24 : Source := (((Grid.page6144.discount.append 512 Grid.page6656.discount).append 1024 (Grid.page7168.discount.append 512 Grid.page7680.discount)).append 2048 ((Grid.page8704.discount.append 512 Grid.page18432.discount).append 1024 (Grid.page18944.discount.append 512 Grid.page20480.discount)))
private theorem q31xRead24Ok : q31xRead24.Valid 4096 Sample.v := (((Grid.verified6144.1.append Grid.verified6656.1).append (Grid.verified7168.1.append Grid.verified7680.1)).append ((Grid.verified8704.1.append Grid.verified18432.1).append (Grid.verified18944.1.append Grid.verified20480.1)))
private def q31xRead25 : Source := (q31xRead24.block 8 0xf000d000b80088007800480024000c0)
private theorem q31xRead25Ok : q31xRead25.Valid 8 Sample.v := (q31xRead24Ok.block (m:=8) (code:=0xf000d000b80088007800480024000c0) (by decide +kernel))
private def q31xRead26 : Source := (((Grid.page6144.price.append 512 Grid.page6656.price).append 1024 (Grid.page7680.price.append 512 Grid.page8192.price)).append 2048 (Grid.page18432.price.append 512 Grid.page19968.price))
private theorem q31xRead26Ok : q31xRead26.Valid 3072 Sample.U := (((Grid.verified6144.2.append Grid.verified6656.2).append (Grid.verified7680.2.append Grid.verified8192.2)).append (Grid.verified18432.2.append Grid.verified19968.2))
private def q31xRead27 : Source := (q31xRead26.block 8 0xa000800080007000400030001800000)
private theorem q31xRead27Ok : q31xRead27.Valid 8 Sample.U := (q31xRead26Ok.block (m:=8) (code:=0xa000800080007000400030001800000) (by decide +kernel))
private def q31xRead28 : Source := (((Grid.page6144.price.append 512 Grid.page6656.price).append 1024 (Grid.page7680.price.append 512 Grid.page8192.price)).append 2048 ((Grid.page9216.price.append 512 Grid.page18944.price).append 1024 (Grid.page19968.price.append 512 Grid.page21504.price)))
private theorem q31xRead28Ok : q31xRead28.Valid 4096 Sample.U := (((Grid.verified6144.2.append Grid.verified6656.2).append (Grid.verified7680.2.append Grid.verified8192.2)).append ((Grid.verified9216.2.append Grid.verified18944.2).append (Grid.verified19968.2.append Grid.verified21504.2)))
private def q31xRead29 : Source := (q31xRead28.block 8 0xe010c010b0108010701040103010181)
private theorem q31xRead29Ok : q31xRead29.Valid 8 Sample.U := (q31xRead28Ok.block (m:=8) (code:=0xe010c010b0108010701040103010181) (by decide +kernel))
private def q31xRead30 : Source := (((Grid.page6144.price.append 512 Grid.page6656.price).append 1024 (Grid.page7168.price.append 512 Grid.page7680.price)).append 2048 ((Grid.page8704.price.append 512 Grid.page18432.price).append 1024 (Grid.page18944.price.append 512 Grid.page20480.price)))
private theorem q31xRead30Ok : q31xRead30.Valid 4096 Sample.U := (((Grid.verified6144.2.append Grid.verified6656.2).append (Grid.verified7168.2.append Grid.verified7680.2)).append ((Grid.verified8704.2.append Grid.verified18432.2).append (Grid.verified18944.2.append Grid.verified20480.2)))
private def q31xRead31 : Source := (q31xRead30.block 8 0xf000d000b80088007800480024000c0)
private theorem q31xRead31Ok : q31xRead31.Valid 8 Sample.U := (q31xRead30Ok.block (m:=8) (code:=0xf000d000b80088007800480024000c0) (by decide +kernel))
private def q31xRead32 : Source := (q31xRead30.block 8 0xf010d010b81088107810481024100c1)
private theorem q31xRead32Ok : q31xRead32.Valid 8 Sample.U := (q31xRead30Ok.block (m:=8) (code:=0xf010d010b81088107810481024100c1) (by decide +kernel))
private def q31xRead33 : Source := (Grid.page0.discount.pull 8 0x91c6bbc9947210f475)
private theorem q31xRead33Ok : q31xRead33.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x91c6bbc9947210f475)
private def q31xRead34 : Source := (Grid.page0.discount.pull 8 0x1a8d0682f170b85c2e)
private theorem q31xRead34Ok : q31xRead34.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x1a8d0682f170b85c2e)
private def q31xRead35 : Source := (((Grid.page0.discount.pull 5 0x31188c46231).append 5 (Grid.page512.discount.slice 113 1)).append 6 (Grid.page0.discount.pull 2 0x6231))
private theorem q31xRead35Ok : q31xRead35.Valid 8 Sample.v :=
  (((Grid.verified0.1.pullFull 5 0x31188c46231).append (Grid.verified512.1.slice (i:=113) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 2 0x6231))
private def q31xRead36 : Source := (((Grid.page0.discount.pull 5 0x141a0d068341).append 5 (Grid.page1024.discount.slice 193 1)).append 6 (Grid.page0.discount.pull 2 0x28341))
private theorem q31xRead36Ok : q31xRead36.Valid 8 Sample.v :=
  (((Grid.verified0.1.pullFull 5 0x141a0d068341).append (Grid.verified1024.1.slice (i:=193) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 2 0x28341))
private def q31xRead37 : Source := (((Grid.page0.discount.pull 5 0x7a3b1c8e26f).append 5 (Grid.page512.discount.slice 232 1)).append 6 (Grid.page0.discount.pull 2 0x162ac))
private theorem q31xRead37Ok : q31xRead37.Valid 8 Sample.v :=
  (((Grid.verified0.1.pullFull 5 0x7a3b1c8e26f).append (Grid.verified512.1.slice (i:=232) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 2 0x162ac))
private def q31xRead38 : Source := (((Grid.page0.discount.pull 5 0x1eaeff5797c6).append 5 (Grid.page1536.discount.slice 170 1)).append 6 (Grid.page512.discount.pull 2 0xe86b))
private theorem q31xRead38Ok : q31xRead38.Valid 8 Sample.v :=
  (((Grid.verified0.1.pullFull 5 0x1eaeff5797c6).append (Grid.verified1536.1.slice (i:=170) (m:=1) (by decide +kernel))).append (Grid.verified512.1.pullFull 2 0xe86b))
def q31xInput : Cubes := ⟨⟨⟨packedWord(8,42,288232025419153408,0xd80000000030000000000c00000000009000000000180000000003000000000060000000000000000000),true⟩,⟨packedWord(8,42,288232128498368512,0xea0000000034800000000c6000000000a8000000001e0000000004800000000060000000000000000000),true⟩⟩,⟨⟨packedWord(8,0,288230389345851277,0x0),true⟩,⟨packedWord(8,33,288230393743897788,0x83126e984189374c0000000010624dd3083126e984189374c20c49ba610624dd30),true⟩⟩,⟨⟨packedWord(8,44,288231475663339520,0xbb7c00000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(8,44,288234696620376064,0xea5b00000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(8,0,288231475663339520,0x0),true⟩,⟨packedWord(8,0,288256764430778368,0x0),true⟩⟩⟩
def q31xLeaf : LeafData := ⟨⟨⟨q31xRead2,q31xRead4⟩,⟨⟨packedWord(8,33,288230376151711744,0xc00000006000000030000000000000000000000000000000000000000000000000),true⟩,⟨q31xRead5,q31xRead6⟩⟩,⟨⟨packedWord(8,40,288231839661817856,0x9f900000009f30000000bb9000000054200000003c70000000205000000010a00000000000000000),true⟩,⟨q31xRead8,q31xRead9⟩⟩,⟨packedWord(8,44,288285351733099344,0xc8000000b090000000000000000000000000000000000000000000000000000000),packedWord(8,0,288322002120695245,0x0)⟩,⟨q31xRead11,q31xRead13⟩,⟨⟨q31xRead14,⟨q31xRead15,q31xRead16⟩⟩,⟨q31xRead17,⟨q31xRead18,q31xRead19⟩⟩⟩,⟨q31xRead20,q31xRead21⟩,⟨q31xRead22,q31xRead23⟩,⟨⟨packedWord(8,36,288231475694352466,0x2109e4c005b1ef882f07543c744d70587c64fd0e2e094a92d262b4b28cf1b),packedWord(8,36,288231475738349619,0x4fea96e00a300e394eb03650173a28035aaa931c108cf992154bfd1efb380)⟩,⟨packedWord(8,45,288257618532963292,0xbe17ecb7d800000000000c353c4857f332d9622a1e190dec4ad6acc38b79a6f1a206dcb0d350ef804d0a281f),packedWord(8,46,288275837133596607,0xe5cc37dc9801fbab0bb2c0000000000021f44ff25c7681f255e098f1eca6901b771736216abcf51bc64564bd1f)⟩,⟨packedWord(8,38,288230435339510763,0xcd79493b6f35e524edb000000000335e524edbcd79493b6f35e524edbcd79493b6f35e524edb),packedWord(8,40,288230462606438523,0xebdee58f85ebdee58f850000000000ebdee58f85ebdee58f85ebdee58f85ebdee58f85ebdee58f85)⟩,⟨packedWord(8,40,288230376151711744,0xfe77d1b763fe7a4d2a7afe7ce1cd4100000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(8,41,288231917311813032,0x3493d97dd88000000000000000000000000000000000000000000000000000),true⟩⟩⟩,⟨⟨q31xRead25,none⟩,⟨⟨q31xRead27,q31xRead29⟩,⟨q31xRead31,q31xRead32⟩,q31xRead33,q31xRead34,⟨packedWord(8,38,288231481463483214,0x9e81ffce041dd78ae1ccf8ae7658fbf53e9eed04fc91e5e302e05e7ffeb6429e9),packedWord(8,39,288231484122803780,0x39ffa6460073ff4c8c235153156158ccf563d4e088d8f77dfa67129e7c78ed33502)⟩,⟨packedWord(8,41,288231598762502934,0xbcfaaeb428d7ce5013f36be72809f9a419e984007154592600985266224870143d4bce700000000000),packedWord(8,41,288231598762774834,0xbcfab7de92d7ce543766abe72a1bb34419e9a62231545930aa28526624c594143d4c68280000000000)⟩,⟨packedWord(8,41,288231642226390082,0xc29809c7ea5bf5ade64eec65cb215a84f77cf98a51bbff93ca3881b1fbb2a414f5c563120000000000),packedWord(8,41,288231642226681658,0xc29813884ddbf5b2684cec65cd4720e4f77d251821bbffa2743881b1ffd3fc14f5c607ea0000000000)⟩⟩,⟨⟨packedWord(8,38,288230435339510763,0xcd79493b6f35e524edb000000000335e524edbcd79493b6f35e524edbcd79493b6f35e524edb),packedWord(8,40,288230462606438523,0xebdee58f85ebdee58f850000000000ebdee58f85ebdee58f85ebdee58f85ebdee58f85ebdee58f85),packedWord(8,39,288230446420542428,0xaf02883c935e051079240000000005781441e49af02883c935e05107926bc0a20f24d781441e49),packedWord(8,39,288230446420542429,0xaf02883c935e051079240000000005781441e49af02883c935e05107926bc0a20f24d781441e49)⟩,⟨packedWord(8,38,288231223738139255,0xa00322cb6a800c8b2da0000000002800c8b2daa00322cb6a800c8b2daa00322cb6a800c8b2da),packedWord(8,37,288231330081052718,0xf6e230aeefb71185774000000001edc4615ddf6e230aeefb71185777db88c2bbbedc4615dd),packedWord(8,38,288231278084917776,0x9128c8b81a44a322e06000000000244a322e069128c8b81a44a322e069128c8b81a44a322e06),packedWord(8,38,288231278084917777,0x9128c8b81a44a322e06000000000244a322e069128c8b81a44a322e069128c8b81a44a322e06)⟩,⟨packedWord(8,40,288230846273382976,0x8753d54da4828b4b9bdc828b4b9bdc23c37a8ddd17dd971af90bdfec430b05e8ef86400000000000),packedWord(8,40,288230871656239925,0x84d1343d6d816ae5b5b47f39ddfbb52974c41a681dda8b10d411f4a79ad105f6fcbefb0000000000),packedWord(8,40,288230858928577774,0x863a60d6c282307ea84780f28094f826aad239d91ae485db0a0eec1219f905f0c590ae0000000000),packedWord(8,40,288230858928577775,0x863a60d6c282307ea84780f28094f826aad239d91ae485db0a0eec1219f905f0c590ae0000000000)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨packedWord(8,39,288230962002574946,0xe0474c10fdb38dbd46125e6ce7112224faf2fcf2eac3f5c1a2f5ce531f02f9c974590000000000),packedWord(8,38,288231290003158661,0xa7906973e6949a086e3418bff49752d162fccf396832a5d893043c7b00d0edfe73c000000000),packedWord(8,39,288231097251920855,0xa858b727cd49b1e695fda9005c48a1f4777718e2d1eeb304e34087b36202aaeb34d18000000000),packedWord(8,39,288231097251920856,0xa858b727cd49b1e695fda9005c48a1f4777718e2d1eeb304e34087b36202aaeb34d18000000000)⟩⟩,⟨packedWord(8,41,288231598762502934,0xbcfaaeb428d7ce5013f36be72809f9a419e984007154592600985266224870143d4bce700000000000),packedWord(8,41,288231642226681658,0xc29813884ddbf5b2684cec65cd4720e4f77d251821bbffa2743881b1ffd3fc14f5c607ea0000000000),packedWord(8,41,288231620295020939,0xc020576b78da12666f05ec2dc2033cc487ea8557f187871a93a8699c7bcd6c149b0253140000000000),packedWord(8,41,288231620295020940,0xc020576b78da12666f05ec2dc2033cc487ea8557f187871a93a8699c7bcd6c149b0253140000000000)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨⟨packedWord(8,44,288285351733099344,0xc8000000b090000000000000000000000000000000000000000000000000000000),packedWord(8,0,288322002120695245,0x0),packedWord(8,44,288299095628449369,0x8edb6db78960000000000000000000000000000000000000000000000000000000),packedWord(8,44,288299095628449370,0x8edb6db78960000000000000000000000000000000000000000000000000000000)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q31xLeafValid : q31xLeaf.Valid 8 := ⟨⟨⟨q31xRead2Ok,q31xRead4Ok⟩,⟨q31xRead5Ok,q31xRead6Ok⟩,⟨q31xRead8Ok,q31xRead9Ok⟩,⟨q31xRead11Ok,q31xRead13Ok⟩,⟨⟨q31xRead14Ok,⟨q31xRead15Ok,q31xRead16Ok⟩⟩,⟨q31xRead17Ok,⟨q31xRead18Ok,q31xRead19Ok⟩⟩⟩,⟨q31xRead20Ok,q31xRead21Ok⟩,⟨q31xRead22Ok,q31xRead23Ok⟩⟩,⟨⟨q31xRead25Ok,(by intro t ht; cases ht)⟩,⟨⟨q31xRead27Ok,q31xRead29Ok⟩,⟨q31xRead31Ok,q31xRead32Ok⟩,q31xRead33Ok,q31xRead34Ok⟩⟩,(by intro t ht; cases ht)⟩
def q31xPay : BasicRead := ⟨⟨q31xRead35,q31xRead36⟩,⟨q31xRead37,q31xRead38⟩,(.right ⟨packedWord(8,45,288232275975957296,0x99d2e8bf3e2366071baf355c32d85862020b13b0d4c5c0335ffdb969809c1bd58f6c0350e74f28e00000000000),packedWord(8,45,288232540946095317,0xf3be592ed255760e27e14fa38be11aea6c121111a2a3b0622ce5471e01d4763dc53403b0f73ec4000000000000)⟩ ⟨⟨packedWord(8,41,288231598762502934,0xbcfaaeb428d7ce5013f36be72809f9a419e984007154592600985266224870143d4bce700000000000),packedWord(8,41,288231642226681658,0xc29813884ddbf5b2684cec65cd4720e4f77d251821bbffa2743881b1ffd3fc14f5c607ea0000000000)⟩,⟨packedWord(8,38,288230392572505751,0x27e7bdd2189fd9e18830000000001b1f0efbb877c276e54612c683760a61b6c3bdabc86d5ec9),packedWord(8,40,288230413238994930,0x510b1517c5528a4c3220000000000076321054d97d7ed2095c853168929c81109a34f685151e43b3)⟩⟩),⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩⟩
theorem q31xPayValid : q31xPay.Valid 8 := ⟨⟨q31xRead35Ok,q31xRead36Ok⟩,⟨q31xRead37Ok,q31xRead38Ok⟩⟩
theorem q31xCheck : Mixed.ExactPayment.basic q31xLeaf 8 pMiddleTwo .post q31xInput q31xPay = true := by decide +kernel
theorem q31xDone  : Solved pMiddleTwo .post 1 8 q31xInput := Mixed.ExactPayment.basic_sound q31xLeafValid q31xPayValid q31xCheck
end FreeOrder.FullInfo.Packed.GenTwoPost
