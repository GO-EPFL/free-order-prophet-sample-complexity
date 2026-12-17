import FreeOrder.FullInfo.FastPayment
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.MidFivePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFiveLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q665xRead1 : Source := (((Grid.page12288.discount.append 512 Grid.page13312.discount).append 1024 (Grid.page11776.discount.append 512 Grid.page12800.discount)).append 2048 Grid.page13824.discount)
private theorem q665xRead1Ok : q665xRead1.Valid 2560 Sample.v := (((Grid.verified12288.1.append Grid.verified13312.1).append (Grid.verified11776.1.append Grid.verified12800.1)).append Grid.verified13824.1)
private def q665xRead2 : Source := (q665xRead1.block 7 0x800070007000000048002800180)
private theorem q665xRead2Ok : q665xRead2.Valid 7 Sample.v := (q665xRead1Ok.block (m:=7) (code:=0x800070007000000048002800180) (by decide +kernel))
private def q665xRead3 : Source := ((Grid.page12800.discount.append 512 Grid.page13824.discount).append 1024 (Grid.page12288.discount.append 512 Grid.page14336.discount))
private theorem q665xRead3Ok : q665xRead3.Valid 2048 Sample.v := ((Grid.verified12800.1.append Grid.verified13824.1).append (Grid.verified12288.1.append Grid.verified14336.1))
private def q665xRead4 : Source := (q665xRead3.block 7 0x700020002000100040002000100)
private theorem q665xRead4Ok : q665xRead4.Valid 7 Sample.v := (q665xRead3Ok.block (m:=7) (code:=0x700020002000100040002000100) (by decide +kernel))
private def q665xRead5 : Source := (Grid.page0.discount.pull 7 0x154a85429144a853)
private theorem q665xRead5Ok : q665xRead5.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x154a85429144a853)
private def q665xRead6 : Source := (Grid.page0.discount.pull 7 0x158aa5529948aa54)
private theorem q665xRead6Ok : q665xRead6.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x158aa5529948aa54)
private def q665xRead7 : Source := (Grid.page5632.discount.pull 7 0x421eaf56cb1e00e8)
private theorem q665xRead7Ok : q665xRead7.Valid 7 Sample.v :=
  (Grid.verified5632.1.pullFull 7 0x421eaf56cb1e00e8)
private def q665xRead8 : Source := (Grid.page5632.discount.pull 7 0x425ecf66d32202e9)
private theorem q665xRead8Ok : q665xRead8.Valid 7 Sample.v :=
  (Grid.verified5632.1.pullFull 7 0x425ecf66d32202e9)
private def q665xRead9 : Source := (((Grid.page11776.discount.append 512 Grid.page12288.discount).append 1024 (Grid.page10752.discount.append 512 Grid.page11264.discount)).append 2048 Grid.page12800.discount)
private theorem q665xRead9Ok : q665xRead9.Valid 2560 Sample.v := (((Grid.verified11776.1.append Grid.verified12288.1).append (Grid.verified10752.1.append Grid.verified11264.1)).append Grid.verified12800.1)
private def q665xRead10 : Source := (q665xRead9.block 7 0x88a018a022f068a050a030a000a)
private theorem q665xRead10Ok : q665xRead10.Valid 7 Sample.v := (q665xRead9Ok.block (m:=7) (code:=0x88a018a022f068a050a030a000a) (by decide +kernel))
private def q665xRead11 : Source := (((Grid.page12288.discount.append 512 Grid.page12800.discount).append 1024 (Grid.page11776.discount.append 512 Grid.page13312.discount)).append 2048 Grid.page13824.discount)
private theorem q665xRead11Ok : q665xRead11.Valid 2560 Sample.v := (((Grid.verified12288.1.append Grid.verified12800.1).append (Grid.verified11776.1.append Grid.verified13312.1)).append Grid.verified13824.1)
private def q665xRead12 : Source := (q665xRead11.block 7 0x8d903d9065700d9045703d900d9)
private theorem q665xRead12Ok : q665xRead12.Valid 7 Sample.v := (q665xRead11Ok.block (m:=7) (code:=0x8d903d9065700d9045703d900d9) (by decide +kernel))
private def q665xRead13 : Source := (Grid.aux512.phi.append 256 Grid.aux256.phi)
private theorem q665xRead13Ok : q665xRead13.Valid 512 Sample.phi := (Grid.certified512.phi.append Grid.certified256.phi)
private def q665xRead14 : Source := (q665xRead13.block 7 0x26002601a8002601a800260026)
private theorem q665xRead14Ok : q665xRead14.Valid 7 Sample.phi := (q665xRead13Ok.block (m:=7) (code:=0x26002601a8002601a800260026) (by decide +kernel))
private def q665xRead15 : Source := (Grid.aux512.dphi.append 256 Grid.aux256.dphi)
private theorem q665xRead15Ok : q665xRead15.Valid 512 Sample.dphi := (Grid.certified512.dphi.append Grid.certified256.dphi)
private def q665xRead16 : Source := (q665xRead15.block 7 0x26002601a8002601a800260026)
private theorem q665xRead16Ok : q665xRead16.Valid 7 Sample.dphi := (q665xRead15Ok.block (m:=7) (code:=0x26002601a8002601a800260026) (by decide +kernel))
private def q665xRead17 : Source := (q665xRead15.block 7 0x27002701a9002701a900270027)
private theorem q665xRead17Ok : q665xRead17.Valid 7 Sample.dphi := (q665xRead15Ok.block (m:=7) (code:=0x27002701a9002701a900270027) (by decide +kernel))
private def q665xRead18 : Source := (((Grid.aux768.phi.pull 4 0x3a9d4ea75).append 4 (Grid.aux512.phi.slice 208 1)).append 5 (Grid.aux768.phi.pull 2 0xea75))
private theorem q665xRead18Ok : q665xRead18.Valid 7 Sample.phi :=
  (((Grid.certified768.phi.short 4 0x3a9d4ea75 (by decide +kernel)).append (Grid.certified512.phi.slice (i:=208) (m:=1) (by decide +kernel))).append (Grid.certified768.phi.short 2 0xea75 (by decide +kernel)))
private def q665xRead19 : Source := (((Grid.aux768.dphi.pull 4 0x3a9d4ea75).append 4 (Grid.aux512.dphi.slice 208 1)).append 5 (Grid.aux768.dphi.pull 2 0xea75))
private theorem q665xRead19Ok : q665xRead19.Valid 7 Sample.dphi :=
  (((Grid.certified768.dphi.short 4 0x3a9d4ea75 (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=208) (m:=1) (by decide +kernel))).append (Grid.certified768.dphi.short 2 0xea75 (by decide +kernel)))
private def q665xRead20 : Source := (((Grid.aux768.dphi.pull 4 0x3b1d8ec76).append 4 (Grid.aux512.dphi.slice 209 1)).append 5 (Grid.aux768.dphi.pull 2 0xec76))
private theorem q665xRead20Ok : q665xRead20.Valid 7 Sample.dphi :=
  (((Grid.certified768.dphi.short 4 0x3b1d8ec76 (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=209) (m:=1) (by decide +kernel))).append (Grid.certified768.dphi.short 2 0xec76 (by decide +kernel)))
private def q665xRead21 : Source := (Grid.aux512.sinc.append 256 Grid.aux256.sinc)
private theorem q665xRead21Ok : q665xRead21.Valid 512 Sample.sinc := (Grid.certified512.sinc.append Grid.certified256.sinc)
private def q665xRead22 : Source := (q665xRead21.block 7 0x26002601a8002601a800260026)
private theorem q665xRead22Ok : q665xRead22.Valid 7 Sample.sinc := (q665xRead21Ok.block (m:=7) (code:=0x26002601a8002601a800260026) (by decide +kernel))
private def q665xRead23 : Source := (((Grid.aux768.sinc.pull 4 0x3b1d8ec76).append 4 (Grid.aux512.sinc.slice 209 1)).append 5 (Grid.aux768.sinc.pull 2 0xec76))
private theorem q665xRead23Ok : q665xRead23.Valid 7 Sample.sinc :=
  (((Grid.certified768.sinc.short 4 0x3b1d8ec76 (by decide +kernel)).append (Grid.certified512.sinc.slice (i:=209) (m:=1) (by decide +kernel))).append (Grid.certified768.sinc.short 2 0xec76 (by decide +kernel)))
private def q665xRead24 : Source := (Grid.aux512.th.append 256 Grid.aux256.th)
private theorem q665xRead24Ok : q665xRead24.Valid 512 Sample.th := (Grid.certified512.th.append Grid.certified256.th)
private def q665xRead25 : Source := (q665xRead24.block 7 0x26002601a8002601a800260026)
private theorem q665xRead25Ok : q665xRead25.Valid 7 Sample.th := (q665xRead24Ok.block (m:=7) (code:=0x26002601a8002601a800260026) (by decide +kernel))
private def q665xRead26 : Source := (((Grid.aux768.th.pull 4 0x3b1d8ec76).append 4 (Grid.aux512.th.slice 209 1)).append 5 (Grid.aux768.th.pull 2 0xec76))
private theorem q665xRead26Ok : q665xRead26.Valid 7 Sample.th :=
  (((Grid.certified768.th.short 4 0x3b1d8ec76 (by decide +kernel)).append (Grid.certified512.th.slice (i:=209) (m:=1) (by decide +kernel))).append (Grid.certified768.th.short 2 0xec76 (by decide +kernel)))
private def q665xRead27 : Source := (((Grid.page12800.discount.append 512 Grid.page13312.discount).append 1024 (Grid.page11776.discount.append 512 Grid.page12288.discount)).append 2048 Grid.page13824.discount)
private theorem q665xRead27Ok : q665xRead27.Valid 2560 Sample.v := (((Grid.verified12800.1.append Grid.verified13312.1).append (Grid.verified11776.1.append Grid.verified12288.1)).append Grid.verified13824.1)
private def q665xRead28 : Source := (q665xRead27.block 7 0x980028002800780054003400040)
private theorem q665xRead28Ok : q665xRead28.Valid 7 Sample.v := (q665xRead27Ok.block (m:=7) (code:=0x980028002800780054003400040) (by decide +kernel))
private def q665xRead29 : Source := (Grid.aux512.phi.pull 7 0x30d8632619ed86c3)
private theorem q665xRead29Ok : q665xRead29.Valid 7 Sample.phi :=
  (Grid.certified512.phi.short 7 0x30d8632619ed86c3 (by decide +kernel))
private def q665xRead30 : Source := (Grid.aux512.dphi.pull 7 0x30d8632619ed86c3)
private theorem q665xRead30Ok : q665xRead30.Valid 7 Sample.dphi :=
  (Grid.certified512.dphi.short 7 0x30d8632619ed86c3 (by decide +kernel))
private def q665xRead31 : Source := (Grid.aux512.dphi.pull 7 0x3118833621f188c4)
private theorem q665xRead31Ok : q665xRead31.Valid 7 Sample.dphi :=
  (Grid.certified512.dphi.short 7 0x3118833621f188c4 (by decide +kernel))
private def q665xRead32 : Source := (((Grid.page12288.price.append 512 Grid.page13312.price).append 1024 (Grid.page11776.price.append 512 Grid.page12800.price)).append 2048 Grid.page13824.price)
private theorem q665xRead32Ok : q665xRead32.Valid 2560 Sample.U := (((Grid.verified12288.2.append Grid.verified13312.2).append (Grid.verified11776.2.append Grid.verified12800.2)).append Grid.verified13824.2)
private def q665xRead33 : Source := (q665xRead32.block 7 0x800070007000000048002800180)
private theorem q665xRead33Ok : q665xRead33.Valid 7 Sample.U := (q665xRead32Ok.block (m:=7) (code:=0x800070007000000048002800180) (by decide +kernel))
private def q665xRead34 : Source := ((Grid.page12800.price.append 512 Grid.page13824.price).append 1024 (Grid.page12288.price.append 512 Grid.page14336.price))
private theorem q665xRead34Ok : q665xRead34.Valid 2048 Sample.U := ((Grid.verified12800.2.append Grid.verified13824.2).append (Grid.verified12288.2.append Grid.verified14336.2))
private def q665xRead35 : Source := (q665xRead34.block 7 0x701020102010101040102010101)
private theorem q665xRead35Ok : q665xRead35.Valid 7 Sample.U := (q665xRead34Ok.block (m:=7) (code:=0x701020102010101040102010101) (by decide +kernel))
private def q665xRead36 : Source := (((Grid.page12800.price.append 512 Grid.page13312.price).append 1024 (Grid.page11776.price.append 512 Grid.page12288.price)).append 2048 Grid.page13824.price)
private theorem q665xRead36Ok : q665xRead36.Valid 2560 Sample.U := (((Grid.verified12800.2.append Grid.verified13312.2).append (Grid.verified11776.2.append Grid.verified12288.2)).append Grid.verified13824.2)
private def q665xRead37 : Source := (q665xRead36.block 7 0x980028002800780054003400040)
private theorem q665xRead37Ok : q665xRead37.Valid 7 Sample.U := (q665xRead36Ok.block (m:=7) (code:=0x980028002800780054003400040) (by decide +kernel))
private def q665xRead38 : Source := (q665xRead36.block 7 0x981028102810781054103410041)
private theorem q665xRead38Ok : q665xRead38.Valid 7 Sample.U := (q665xRead36Ok.block (m:=7) (code:=0x981028102810781054103410041) (by decide +kernel))
private def q665xRead39 : Source := (Grid.page0.discount.pull 7 0x6ff5badcd61f1f7e)
private theorem q665xRead39Ok : q665xRead39.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x6ff5badcd61f1f7e)
private def q665xRead40 : Source := (Grid.page0.discount.pull 7 0x2994aa5522913498)
private theorem q665xRead40Ok : q665xRead40.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x2994aa5522913498)
private def q665xRead41 : Source := (Grid.aux512.psi.pull 7 0x30d8632619ed86c3)
private theorem q665xRead41Ok : q665xRead41.Valid 7 Sample.psi :=
  (Grid.certified512.psi.short 7 0x30d8632619ed86c3 (by decide +kernel))
private def q665xRead42 : Source := (Grid.aux512.psi.pull 7 0x3118833621f188c4)
private theorem q665xRead42Ok : q665xRead42.Valid 7 Sample.psi :=
  (Grid.certified512.psi.short 7 0x3118833621f188c4 (by decide +kernel))
private def q665xRead43 : Source := (Grid.aux512.psi.append 256 Grid.aux256.psi)
private theorem q665xRead43Ok : q665xRead43.Valid 512 Sample.psi := (Grid.certified512.psi.append Grid.certified256.psi)
private def q665xRead44 : Source := (q665xRead43.block 7 0x26002601a8002601a800260026)
private theorem q665xRead44Ok : q665xRead44.Valid 7 Sample.psi := (q665xRead43Ok.block (m:=7) (code:=0x26002601a8002601a800260026) (by decide +kernel))
private def q665xRead45 : Source := (((Grid.aux768.psi.pull 4 0x3b1d8ec76).append 4 (Grid.aux512.psi.slice 209 1)).append 5 (Grid.aux768.psi.pull 2 0xec76))
private theorem q665xRead45Ok : q665xRead45.Valid 7 Sample.psi :=
  (((Grid.certified768.psi.short 4 0x3b1d8ec76 (by decide +kernel)).append (Grid.certified512.psi.slice (i:=209) (m:=1) (by decide +kernel))).append (Grid.certified768.psi.short 2 0xec76 (by decide +kernel)))
private def q665xRead46 : Source := (Grid.page512.discount.append 512 Grid.page0.discount)
private theorem q665xRead46Ok : q665xRead46.Valid 1024 Sample.v := (Grid.verified512.1.append Grid.verified0.1)
private def q665xRead47 : Source := (q665xRead46.block 7 0x26002603a8002603a800260026)
private theorem q665xRead47Ok : q665xRead47.Valid 7 Sample.v := (q665xRead46Ok.block (m:=7) (code:=0x26002603a8002603a800260026) (by decide +kernel))
private def q665xRead48 : Source := (Grid.page512.discount.pull 7 0x5d6ead0badd6eb75)
private theorem q665xRead48Ok : q665xRead48.Valid 7 Sample.v :=
  (Grid.verified512.1.pullFull 7 0x5d6ead0badd6eb75)
private def q665xRead49 : Source := (Grid.page512.discount.pull 7 0x5babee4a8b2e9b40)
private theorem q665xRead49Ok : q665xRead49.Valid 7 Sample.v :=
  (Grid.verified512.1.pullFull 7 0x5babee4a8b2e9b40)
private def q665xRead50 : Source := (Grid.page1024.discount.pull 7 0x56e90a59ac8e4d14)
private theorem q665xRead50Ok : q665xRead50.Valid 7 Sample.v :=
  (Grid.verified1024.1.pullFull 7 0x56e90a59ac8e4d14)
def q665xInput : Cubes := ⟨⟨⟨packedWord(7,39,288233571607379968,0x1e0000000024000000004800000000300000000000000000030000000003000000000),true⟩,⟨packedWord(7,40,288233674686595072,0x9000000000600000000060000000003000000000000000000060000000003000000000),true⟩⟩,⟨⟨packedWord(7,0,288230422331200110,0x0),true⟩,⟨packedWord(7,0,288230436624851272,0x0),true⟩⟩,⟨⟨packedWord(7,40,288233086141857792,0xbb7c000000bb7c0000000000000000bb7c0000000000000000bb7c000000bb7c000000),true⟩,⟨packedWord(7,40,288233891381116928,0xbb7c000000bb7c0000000000000000bb7c000000bb7c000000bb7c000000bb7c000000),true⟩⟩,⟨⟨packedWord(7,37,288231338224386048,0x40000000020000000010000000008000000004000000000000000000000000000),true⟩,⟨packedWord(7,37,288231406943862784,0x40000000020000000010000000008000000004000000000000000000000000000),true⟩⟩⟩
def q665xLeaf : LeafData := ⟨⟨⟨q665xRead2,q665xRead4⟩,⟨⟨packedWord(7,31,288230397894983680,0x1000000018000000300000002000000000000001800000020000000),true⟩,⟨q665xRead5,q665xRead6⟩⟩,⟨⟨packedWord(7,35,288231941398855680,0x1040000001700000002e0000000240000000000000001c8000000210000000),true⟩,⟨q665xRead7,q665xRead8⟩⟩,⟨packedWord(7,0,288250367272216656,0x0),packedWord(7,0,288256554999992461,0x0)⟩,⟨q665xRead10,q665xRead12⟩,⟨⟨q665xRead14,⟨q665xRead16,q665xRead17⟩⟩,⟨q665xRead18,⟨q665xRead19,q665xRead20⟩⟩⟩,⟨q665xRead22,q665xRead23⟩,⟨q665xRead25,q665xRead26⟩,⟨⟨packedWord(7,32,288231476821959266,0x1f78317719767fc14d4fb2cf835deac11f7831774d4fb2cf),packedWord(7,32,288231477650418780,0x3607d66528a6263b84cdc033b8db7d81187a9fe859b64a1c)⟩,⟨packedWord(7,38,288239826010596626,0x372cd620c88fb55dc7f6859ce50663413ce9824000000000b7e3c9feb58f7d2f282),packedWord(7,39,288242899374673460,0x1098d79d59d74a94e368321d9240bc2dc267e76a0000000001774cb8b92975b3b24a8)⟩,⟨packedWord(7,36,288230655965295302,0xeec7fe9e3000000000000000000000000000000000000),packedWord(7,37,288230720062643370,0x17caed057c0000000005f2bb415f0000000000000000000)⟩,⟨packedWord(7,31,288231453297936562,0xd34d04c13df415581cd50f769496b8c5fbe0812bd96fb0),true⟩,⟨packedWord(7,38,288231765681850798,0x23097beedf8c25efbb7c0000000008c25efbb7e3256b2bd98c25efbb7e3097beedf),true⟩⟩⟩,⟨⟨q665xRead28,(some ⟨⟨q665xRead29,⟨q665xRead30,q665xRead31⟩⟩,⟨q665xRead16,q665xRead20⟩,⟨⟨q665xRead14,⟨q665xRead16,q665xRead17⟩⟩,⟨q665xRead18,⟨q665xRead19,q665xRead20⟩⟩⟩⟩)⟩,⟨⟨q665xRead33,q665xRead35⟩,⟨q665xRead37,q665xRead38⟩,q665xRead39,q665xRead40,⟨packedWord(7,35,288231507764729266,0xcc4a42101989484207181d20cd7c1a644f4cc4a421038c0e9066),packedWord(7,35,288231514619569227,0xf9bd06f89f37a0df18afaa216d6f362302076903de6b15f371c7)⟩,⟨packedWord(7,38,288232356952479782,0x3bfd11a0eb922ef4f3de48bbd3cf7314bd374b0000000000c184856dbd8845a255b),packedWord(7,38,288232356953193479,0x3bfd14a557922efc213a48bbf084e314bd5d0a4000000000c1848f0c118845b55a4)⟩,⟨packedWord(7,39,288232409883910954,0x1186b3ff74d7d50e63812faa1cc702307190c51e00000000017d50e63811838c8628f),packedWord(7,39,288232409884663304,0x1186b4e91cd7d50f9a38afaa1f34713071932dd200000000017d50f9a389838c996e9)⟩⟩,⟨⟨packedWord(7,36,288230655965295302,0xeec7fe9e3000000000000000000000000000000000000),packedWord(7,37,288230720062643370,0x17caed057c0000000005f2bb415f0000000000000000000),packedWord(7,37,288230684720472023,0x1296161dd100000000020ea3af348000000000000000000),packedWord(7,37,288230684720472024,0x1296161dd100000000020ea3af348000000000000000000)⟩,⟨packedWord(7,35,288231280266588579,0x7360ccdda00000000000000000000000000000000000),packedWord(7,35,288231345501505697,0x64a7b0609000000001929ec182400000000000000000),packedWord(7,35,288231313647035826,0x6d12f64d6000000000d6cb4210000000000000000000),packedWord(7,35,288231313647035827,0x6d12f64d6000000000d6cb4210000000000000000000)⟩,⟨packedWord(7,37,288231204045846621,0x4e89d2dcb58da77788ac6d3bbc4522dc81ce180000000020465075068801660a8),packedWord(7,37,288231222761906001,0x56977ce5c1e8dc8f11ef46e4788f408d5c0298000000001e8dc8f11e811ab8053),packedWord(7,37,288231213518599684,0x52ddf7da89bdd132372dee8991b9325bbdc8c0000000001f69ec79b6848f6d107),packedWord(7,37,288231213518599685,0x52ddf7da89bdd132372dee8991b9325bbdc8c0000000001f69ec79b6848f6d107)⟩,⟨packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0)⟩,⟨packedWord(7,36,288231281201207181,0xeef64bd6d98d0efb5df6eeaefc93638a089b000000000c563323aa692129e5c),packedWord(7,36,288231347486614318,0x88e6d9fbc499665fab9eea3cdd80000000001dce7fd94499665fab000000000),packedWord(7,36,288231318472655634,0xb04b2fcb465dac556fbfb7142820ff7f670e000000000797f07f132691ccf1d),packedWord(7,36,288231318472655635,0xb04b2fcb465dac556fbfb7142820ff7f670e000000000797f07f132691ccf1d)⟩⟩,⟨packedWord(7,38,288232356952479782,0x3bfd11a0eb922ef4f3de48bbd3cf7314bd374b0000000000c184856dbd8845a255b),packedWord(7,39,288232409884663304,0x1186b4e91cd7d50f9a38afaa1f34713071932dd200000000017d50f9a389838c996e9),packedWord(7,39,288232383479819784,0x104ae4472ad51a00a1f02a340143e024ae72e2a20000000001804cccb381860ae32ed),packedWord(7,39,288232383479819785,0x104ae4472ad51a00a1f02a340143e024ae72e2a20000000001804cccb381860ae32ed)⟩,⟨packedWord(7,42,288235493407354172,0x2c87be8521360bdd414ee6ec898b18ea1d468aaea24000000000087867ba9d0cf5b6bdfbec),packedWord(7,43,288238708351010482,0xdcab7b570b4c80adde97444768aed69000000000000248d3acf93cc80adde97400000000000),packedWord(7,42,288236967463673052,0x3034c00f2c65e42e9a138b679ba1d93b0c8cc6d4ab80000000000753291b70747e42342fbd),packedWord(7,42,288236967463673053,0x3034c00f2c65e42e9a138b679ba1d93b0c8cc6d4ab80000000000753291b70747e42342fbd)⟩,⟨⟨packedWord(7,0,288250367272216656,0x0),packedWord(7,0,288256554999992461,0x0),packedWord(7,0,288253046494552544,0x0),packedWord(7,0,288253046494552545,0x0)⟩,⟨packedWord(7,43,288231475663339520,0x19bfc072fd3e9535c2607ae93fdbf86268391cbe4f8ae9dd0d1b4f0000000000049d2af26928),packedWord(7,44,288231475663339520,0xa06abb4e2df8241383599aadb66765d42693fdc786b272632b2c50100000000000693fdc786b2),packedWord(7,44,288231475663339520,0x801f4cfcfa2677b47561be8664470b617530dbea2f8a4fea8cedcdc0000000000057ceb030c99),packedWord(7,44,288231475663339520,0x801f4cfcfa3677b47561bf8664470b618530dbea2f8b4fea8cedcdd0000000000057ceb030c9a)⟩,packedWord(7,42,288235493407354172,0x2c87be8521360bdd414ee6ec898b18ea1d468aaea24000000000087867ba9d0cf5b6bdfbec),packedWord(7,43,288238708351010482,0xdcab7b570b4c80adde97444768aed69000000000000248d3acf93cc80adde97400000000000)⟩⟩,(some ⟨⟨⟨q665xRead41,q665xRead42⟩,⟨q665xRead16,q665xRead20⟩,⟨⟨q665xRead14,⟨q665xRead16,q665xRead17⟩⟩,⟨q665xRead18,⟨q665xRead19,q665xRead20⟩⟩⟩,⟨q665xRead44,q665xRead45⟩,⟨packedWord(7,35,288231361126744003,0x4d1c7121b00000000000000000000000000000000000),packedWord(7,34,288231403495098893,0x3c7fd201f000000003c7fd201f00000000000000000)⟩⟩,⟨packedWord(7,38,288232292100636125,0x3c2dc9b29190a772ee666e5cde8782e1686bbd0000000000c4b5fa12918df87a471),packedWord(7,39,288232388208925839,0x118734fabc57b7d91446b1438b3fdf2f9d7c9c0e00000000016c0f075ea95ccccf03a),packedWord(7,39,288232338979018645,0x103adfb35b94c0d4311f2bd1e5abba229cba885a00000000017b8b16179176a9ffefc),packedWord(7,39,288232338979018646,0x103adfb35b94c0d4311f2bd1e5abba229cba885a00000000017b8b16179176a9ffefc)⟩⟩)⟩
theorem q665xLeafValid : q665xLeaf.Valid 7 := ⟨⟨⟨q665xRead2Ok,q665xRead4Ok⟩,⟨q665xRead5Ok,q665xRead6Ok⟩,⟨q665xRead7Ok,q665xRead8Ok⟩,⟨q665xRead10Ok,q665xRead12Ok⟩,⟨⟨q665xRead14Ok,⟨q665xRead16Ok,q665xRead17Ok⟩⟩,⟨q665xRead18Ok,⟨q665xRead19Ok,q665xRead20Ok⟩⟩⟩,⟨q665xRead22Ok,q665xRead23Ok⟩,⟨q665xRead25Ok,q665xRead26Ok⟩⟩,⟨⟨q665xRead28Ok,(by intro t ht; cases ht; exact ⟨⟨q665xRead29Ok,⟨q665xRead30Ok,q665xRead31Ok⟩⟩,⟨q665xRead16Ok,q665xRead20Ok⟩,⟨⟨q665xRead14Ok,⟨q665xRead16Ok,q665xRead17Ok⟩⟩,⟨q665xRead18Ok,⟨q665xRead19Ok,q665xRead20Ok⟩⟩⟩⟩)⟩,⟨⟨q665xRead33Ok,q665xRead35Ok⟩,⟨q665xRead37Ok,q665xRead38Ok⟩,q665xRead39Ok,q665xRead40Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q665xRead41Ok,q665xRead42Ok⟩,⟨q665xRead16Ok,q665xRead20Ok⟩,⟨⟨q665xRead14Ok,⟨q665xRead16Ok,q665xRead17Ok⟩⟩,⟨q665xRead18Ok,⟨q665xRead19Ok,q665xRead20Ok⟩⟩⟩,⟨q665xRead44Ok,q665xRead45Ok⟩⟩)⟩
def q665xPay : BasicRead := ⟨⟨q665xRead47,q665xRead48⟩,⟨q665xRead49,q665xRead50⟩,(.right ⟨packedWord(7,41,288235403143262354,0x7554c97587dee779e1680f73bcf0b401cbd31ae6f800000000030523a910a6b229f8969c),packedWord(7,42,288236029727843667,0x2ea5fbac3597591ff938cdd647fe4e333a9025ff54000000000006bca23ef274c6be2e846c)⟩ ⟨⟨packedWord(7,38,288232356952479782,0x3bfd11a0eb922ef4f3de48bbd3cf7314bd374b0000000000c184856dbd8845a255b),packedWord(7,39,288232409884663304,0x1186b4e91cd7d50f9a38afaa1f34713071932dd200000000017d50f9a389838c996e9)⟩,⟨packedWord(7,35,288230461094294454,0x73aff26c52dedb7c63fb7b823778cc4afd59bbd4e43c6f884bbe),packedWord(7,36,288230525446980696,0x2aade54be49dceee11e15992dde6ebf99607d97478ad50000000001ed470104)⟩⟩),⟨packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0)⟩,⟨packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0)⟩⟩
theorem q665xPayValid : q665xPay.Valid 7 := ⟨⟨q665xRead47Ok,q665xRead48Ok⟩,⟨q665xRead49Ok,q665xRead50Ok⟩⟩
theorem q665xCheck : Mixed.ExactPayment.basic q665xLeaf 7 pMidFive .long q665xInput q665xPay = true := by decide +kernel
theorem q665xDone  : Solved pMidFive .long 1 7 q665xInput := Mixed.ExactPayment.basic_sound q665xLeafValid q665xPayValid q665xCheck
end FreeOrder.FullInfo.Packed.GenFiveLong
