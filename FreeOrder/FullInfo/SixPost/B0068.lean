import FreeOrder.FullInfo.FastPayment
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.MidSixPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSixPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q68xRead1 : Source := (((Grid.page12800.discount.append 512 Grid.page13312.discount).append 1024 (Grid.page13824.discount.append 512 Grid.page14336.discount)).append 2048 (Grid.page15360.discount.append 512 Grid.page15872.discount))
private theorem q68xRead1Ok : q68xRead1.Valid 3072 Sample.v := (((Grid.verified12800.1.append Grid.verified13312.1).append (Grid.verified13824.1.append Grid.verified14336.1)).append (Grid.verified15360.1.append Grid.verified15872.1))
private def q68xRead2 : Source := (q68xRead1.block 9 0xb0008000800070004000400040002800100)
private theorem q68xRead2Ok : q68xRead2.Valid 9 Sample.v := (q68xRead1Ok.block (m:=9) (code:=0xb0008000800070004000400040002800100) (by decide +kernel))
private def q68xRead3 : Source := (((Grid.page13312.discount.append 512 Grid.page13824.discount).append 1024 (Grid.page15360.discount.append 512 Grid.page14336.discount)).append 2048 (Grid.page15872.discount.append 512 Grid.page16896.discount))
private theorem q68xRead3Ok : q68xRead3.Valid 3072 Sample.v := (((Grid.verified13312.1.append Grid.verified13824.1).append (Grid.verified15360.1.append Grid.verified14336.1)).append (Grid.verified15872.1.append Grid.verified16896.1))
private def q68xRead4 : Source := (q68xRead3.block 9 0xa0009000900040007000400038002000080)
private theorem q68xRead4Ok : q68xRead4.Valid 9 Sample.v := (q68xRead3Ok.block (m:=9) (code:=0xa0009000900040007000400038002000080) (by decide +kernel))
private def q68xRead5 : Source := (Grid.page0.discount.pull 9 0x73391c8e471389c4e070)
private theorem q68xRead5Ok : q68xRead5.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x73391c8e471389c4e070)
private def q68xRead6 : Source := (Grid.page0.discount.pull 9 0x74399cce672391c8e271)
private theorem q68xRead6Ok : q68xRead6.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x74399cce672391c8e271)
private def q68xRead7 : Source := (Grid.page5120.discount.pull 9 0x158a9d4e9741a0d067531)
private theorem q68xRead7Ok : q68xRead7.Valid 9 Sample.v :=
  (Grid.verified5120.1.pullFull 9 0x158a9d4e9741a0d067531)
private def q68xRead8 : Source := (Grid.page5120.discount.pull 9 0x159aa5529942a150a7732)
private theorem q68xRead8Ok : q68xRead8.Valid 9 Sample.v :=
  (Grid.verified5120.1.pullFull 9 0x159aa5529942a150a7732)
private def q68xRead9 : Source := (((Grid.page10752.discount.append 512 Grid.page11264.discount).append 1024 (Grid.page11776.discount.append 512 Grid.page12800.discount)).append 2048 ((Grid.page12288.discount.append 512 Grid.page13312.discount).append 1024 Grid.page13824.discount))
private theorem q68xRead9Ok : q68xRead9.Valid 3584 Sample.v := (((Grid.verified10752.1.append Grid.verified11264.1).append (Grid.verified11776.1.append Grid.verified12800.1)).append ((Grid.verified12288.1.append Grid.verified13312.1).append Grid.verified13824.1))
private def q68xRead10 : Source := (q68xRead9.block 9 0xd6d0c0b0da90aa909a90747046d02ed016d)
private theorem q68xRead10Ok : q68xRead10.Valid 9 Sample.v := (q68xRead9Ok.block (m:=9) (code:=0xd6d0c0b0da90aa909a90747046d02ed016d) (by decide +kernel))
private def q68xRead11 : Source := (((Grid.page11776.discount.append 512 Grid.page12288.discount).append 1024 (Grid.page12800.discount.append 512 Grid.page14848.discount)).append 2048 ((Grid.page13824.discount.append 512 Grid.page14336.discount).append 1024 Grid.page15360.discount))
private theorem q68xRead11Ok : q68xRead11.Valid 3584 Sample.v := (((Grid.verified11776.1.append Grid.verified12288.1).append (Grid.verified12800.1.append Grid.verified14848.1)).append ((Grid.verified13824.1.append Grid.verified14336.1).append Grid.verified15360.1))
private def q68xRead12 : Source := (q68xRead11.block 9 0xd40078a0cd40bd408d4067904c0034001c0)
private theorem q68xRead12Ok : q68xRead12.Valid 9 Sample.v := (q68xRead11Ok.block (m:=9) (code:=0xd40078a0cd40bd408d4067904c0034001c0) (by decide +kernel))
private def q68xRead13 : Source := ((Grid.aux1024.phi.append 256 Grid.aux256.phi).append 512 (Grid.aux512.phi.append 256 Grid.aux768.phi))
private theorem q68xRead13Ok : q68xRead13.Valid 1024 Sample.phi := ((Grid.certified1024.phi.append Grid.certified256.phi).append (Grid.certified512.phi.append Grid.certified768.phi))
private def q68xRead14 : Source := (q68xRead13.block 9 0xbf0375022b022b022b018600bf00bf00bf)
private theorem q68xRead14Ok : q68xRead14.Valid 9 Sample.phi := (q68xRead13Ok.block (m:=9) (code:=0xbf0375022b022b022b018600bf00bf00bf) (by decide +kernel))
private def q68xRead15 : Source := ((Grid.aux1024.dphi.append 256 Grid.aux256.dphi).append 512 (Grid.aux512.dphi.append 256 Grid.aux768.dphi))
private theorem q68xRead15Ok : q68xRead15.Valid 1024 Sample.dphi := ((Grid.certified1024.dphi.append Grid.certified256.dphi).append (Grid.certified512.dphi.append Grid.certified768.dphi))
private def q68xRead16 : Source := (q68xRead15.block 9 0xbf0375022b022b022b018600bf00bf00bf)
private theorem q68xRead16Ok : q68xRead16.Valid 9 Sample.dphi := (q68xRead15Ok.block (m:=9) (code:=0xbf0375022b022b022b018600bf00bf00bf) (by decide +kernel))
private def q68xRead17 : Source := (q68xRead15.block 9 0xc00376022c022c022c018700c000c000c0)
private theorem q68xRead17Ok : q68xRead17.Valid 9 Sample.dphi := (q68xRead15Ok.block (m:=9) (code:=0xc00376022c022c022c018700c000c000c0) (by decide +kernel))
private def q68xRead18 : Source := ((Grid.aux1792.phi.append 256 Grid.aux512.phi).append 512 (Grid.aux1024.phi.append 256 Grid.aux1280.phi))
private theorem q68xRead18Ok : q68xRead18.Valid 1024 Sample.phi := ((Grid.certified1792.phi.append Grid.certified512.phi).append (Grid.certified1024.phi.append Grid.certified1280.phi))
private def q68xRead19 : Source := (q68xRead18.block 9 0x9203f402560256025601b8009200920092)
private theorem q68xRead19Ok : q68xRead19.Valid 9 Sample.phi := (q68xRead18Ok.block (m:=9) (code:=0x9203f402560256025601b8009200920092) (by decide +kernel))
private def q68xRead20 : Source := ((Grid.aux1792.dphi.append 256 Grid.aux512.dphi).append 512 (Grid.aux1024.dphi.append 256 Grid.aux1280.dphi))
private theorem q68xRead20Ok : q68xRead20.Valid 1024 Sample.dphi := ((Grid.certified1792.dphi.append Grid.certified512.dphi).append (Grid.certified1024.dphi.append Grid.certified1280.dphi))
private def q68xRead21 : Source := (q68xRead20.block 9 0x9203f402560256025601b8009200920092)
private theorem q68xRead21Ok : q68xRead21.Valid 9 Sample.dphi := (q68xRead20Ok.block (m:=9) (code:=0x9203f402560256025601b8009200920092) (by decide +kernel))
private def q68xRead22 : Source := (q68xRead20.block 9 0x9303f502570257025701b9009300930093)
private theorem q68xRead22Ok : q68xRead22.Valid 9 Sample.dphi := (q68xRead20Ok.block (m:=9) (code:=0x9303f502570257025701b9009300930093) (by decide +kernel))
private def q68xRead23 : Source := ((Grid.aux1024.sinc.append 256 Grid.aux256.sinc).append 512 (Grid.aux512.sinc.append 256 Grid.aux768.sinc))
private theorem q68xRead23Ok : q68xRead23.Valid 1024 Sample.sinc := ((Grid.certified1024.sinc.append Grid.certified256.sinc).append (Grid.certified512.sinc.append Grid.certified768.sinc))
private def q68xRead24 : Source := (q68xRead23.block 9 0xbf0375022b022b022b018600bf00bf00bf)
private theorem q68xRead24Ok : q68xRead24.Valid 9 Sample.sinc := (q68xRead23Ok.block (m:=9) (code:=0xbf0375022b022b022b018600bf00bf00bf) (by decide +kernel))
private def q68xRead25 : Source := ((Grid.aux1792.sinc.append 256 Grid.aux512.sinc).append 512 (Grid.aux1024.sinc.append 256 Grid.aux1280.sinc))
private theorem q68xRead25Ok : q68xRead25.Valid 1024 Sample.sinc := ((Grid.certified1792.sinc.append Grid.certified512.sinc).append (Grid.certified1024.sinc.append Grid.certified1280.sinc))
private def q68xRead26 : Source := (q68xRead25.block 9 0x9303f502570257025701b9009300930093)
private theorem q68xRead26Ok : q68xRead26.Valid 9 Sample.sinc := (q68xRead25Ok.block (m:=9) (code:=0x9303f502570257025701b9009300930093) (by decide +kernel))
private def q68xRead27 : Source := ((Grid.aux1024.th.append 256 Grid.aux256.th).append 512 (Grid.aux512.th.append 256 Grid.aux768.th))
private theorem q68xRead27Ok : q68xRead27.Valid 1024 Sample.th := ((Grid.certified1024.th.append Grid.certified256.th).append (Grid.certified512.th.append Grid.certified768.th))
private def q68xRead28 : Source := (q68xRead27.block 9 0xbf0375022b022b022b018600bf00bf00bf)
private theorem q68xRead28Ok : q68xRead28.Valid 9 Sample.th := (q68xRead27Ok.block (m:=9) (code:=0xbf0375022b022b022b018600bf00bf00bf) (by decide +kernel))
private def q68xRead29 : Source := ((Grid.aux1792.th.append 256 Grid.aux512.th).append 512 (Grid.aux1024.th.append 256 Grid.aux1280.th))
private theorem q68xRead29Ok : q68xRead29.Valid 1024 Sample.th := ((Grid.certified1792.th.append Grid.certified512.th).append (Grid.certified1024.th.append Grid.certified1280.th))
private def q68xRead30 : Source := (q68xRead29.block 9 0x9303f502570257025701b9009300930093)
private theorem q68xRead30Ok : q68xRead30.Valid 9 Sample.th := (q68xRead29Ok.block (m:=9) (code:=0x9303f502570257025701b9009300930093) (by decide +kernel))
private def q68xRead31 : Source := (((Grid.page12800.discount.append 512 Grid.page13312.discount).append 1024 (Grid.page13824.discount.append 512 Grid.page14336.discount)).append 2048 ((Grid.page14848.discount.append 512 Grid.page15360.discount).append 1024 Grid.page16384.discount))
private theorem q68xRead31Ok : q68xRead31.Valid 3584 Sample.v := (((Grid.verified12800.1.append Grid.verified13312.1).append (Grid.verified13824.1.append Grid.verified14336.1)).append ((Grid.verified14848.1.append Grid.verified15360.1).append Grid.verified16384.1))
private def q68xRead32 : Source := (q68xRead31.block 9 0xc800b800b8008800580070004c0034001c0)
private theorem q68xRead32Ok : q68xRead32.Valid 9 Sample.v := (q68xRead31Ok.block (m:=9) (code:=0xc800b800b8008800580070004c0034001c0) (by decide +kernel))
private def q68xRead33 : Source := ((Grid.aux1536.phi.append 256 Grid.aux512.phi).append 512 (Grid.aux768.phi.append 256 Grid.aux1024.phi))
private theorem q68xRead33Ok : q68xRead33.Valid 1024 Sample.phi := ((Grid.certified1536.phi.append Grid.certified512.phi).append (Grid.certified768.phi.append Grid.certified1024.phi))
private def q68xRead34 : Source := (q68xRead33.block 9 0x13039f022b022b022b0114001300130013)
private theorem q68xRead34Ok : q68xRead34.Valid 9 Sample.phi := (q68xRead33Ok.block (m:=9) (code:=0x13039f022b022b022b0114001300130013) (by decide +kernel))
private def q68xRead35 : Source := ((Grid.aux1536.dphi.append 256 Grid.aux512.dphi).append 512 (Grid.aux768.dphi.append 256 Grid.aux1024.dphi))
private theorem q68xRead35Ok : q68xRead35.Valid 1024 Sample.dphi := ((Grid.certified1536.dphi.append Grid.certified512.dphi).append (Grid.certified768.dphi.append Grid.certified1024.dphi))
private def q68xRead36 : Source := (q68xRead35.block 9 0x13039f022b022b022b0114001300130013)
private theorem q68xRead36Ok : q68xRead36.Valid 9 Sample.dphi := (q68xRead35Ok.block (m:=9) (code:=0x13039f022b022b022b0114001300130013) (by decide +kernel))
private def q68xRead37 : Source := (q68xRead35.block 9 0x1403a0022c022c022c0115001400140014)
private theorem q68xRead37Ok : q68xRead37.Valid 9 Sample.dphi := (q68xRead35Ok.block (m:=9) (code:=0x1403a0022c022c022c0115001400140014) (by decide +kernel))
private def q68xRead38 : Source := (((Grid.page12800.price.append 512 Grid.page13312.price).append 1024 (Grid.page13824.price.append 512 Grid.page14336.price)).append 2048 (Grid.page15360.price.append 512 Grid.page15872.price))
private theorem q68xRead38Ok : q68xRead38.Valid 3072 Sample.U := (((Grid.verified12800.2.append Grid.verified13312.2).append (Grid.verified13824.2.append Grid.verified14336.2)).append (Grid.verified15360.2.append Grid.verified15872.2))
private def q68xRead39 : Source := (q68xRead38.block 9 0xb0008000800070004000400040002800100)
private theorem q68xRead39Ok : q68xRead39.Valid 9 Sample.U := (q68xRead38Ok.block (m:=9) (code:=0xb0008000800070004000400040002800100) (by decide +kernel))
private def q68xRead40 : Source := (((Grid.page13312.price.append 512 Grid.page13824.price).append 1024 (Grid.page15360.price.append 512 Grid.page14336.price)).append 2048 (Grid.page15872.price.append 512 Grid.page16896.price))
private theorem q68xRead40Ok : q68xRead40.Valid 3072 Sample.U := (((Grid.verified13312.2.append Grid.verified13824.2).append (Grid.verified15360.2.append Grid.verified14336.2)).append (Grid.verified15872.2.append Grid.verified16896.2))
private def q68xRead41 : Source := (q68xRead40.block 9 0xa0109010901040107010401038102010081)
private theorem q68xRead41Ok : q68xRead41.Valid 9 Sample.U := (q68xRead40Ok.block (m:=9) (code:=0xa0109010901040107010401038102010081) (by decide +kernel))
private def q68xRead42 : Source := (((Grid.page12800.price.append 512 Grid.page13312.price).append 1024 (Grid.page13824.price.append 512 Grid.page14336.price)).append 2048 ((Grid.page14848.price.append 512 Grid.page15360.price).append 1024 Grid.page16384.price))
private theorem q68xRead42Ok : q68xRead42.Valid 3584 Sample.U := (((Grid.verified12800.2.append Grid.verified13312.2).append (Grid.verified13824.2.append Grid.verified14336.2)).append ((Grid.verified14848.2.append Grid.verified15360.2).append Grid.verified16384.2))
private def q68xRead43 : Source := (q68xRead42.block 9 0xc800b800b8008800580070004c0034001c0)
private theorem q68xRead43Ok : q68xRead43.Valid 9 Sample.U := (q68xRead42Ok.block (m:=9) (code:=0xc800b800b8008800580070004c0034001c0) (by decide +kernel))
private def q68xRead44 : Source := (q68xRead42.block 9 0xc810b810b8108810581070104c1034101c1)
private theorem q68xRead44Ok : q68xRead44.Valid 9 Sample.U := (q68xRead42Ok.block (m:=9) (code:=0xc810b810b8108810581070104c1034101c1) (by decide +kernel))
private def q68xRead45 : Source := ((Grid.page512.discount.pull 8 0xe5d0a40fb396f74182).append 8 (Grid.page1024.discount.slice 109 1))
private theorem q68xRead45Ok : q68xRead45.Valid 9 Sample.v :=
  ((Grid.verified512.1.pullFull 8 0xe5d0a40fb396f74182).append (Grid.verified1024.1.slice (i:=109) (m:=1) (by decide +kernel)))
private def q68xRead46 : Source := (Grid.page0.discount.pull 9 0xef773b9daeb753b1d6eb)
private theorem q68xRead46Ok : q68xRead46.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0xef773b9daeb753b1d6eb)
private def q68xRead47 : Source := ((Grid.aux1536.psi.append 256 Grid.aux512.psi).append 512 (Grid.aux768.psi.append 256 Grid.aux1024.psi))
private theorem q68xRead47Ok : q68xRead47.Valid 1024 Sample.psi := ((Grid.certified1536.psi.append Grid.certified512.psi).append (Grid.certified768.psi.append Grid.certified1024.psi))
private def q68xRead48 : Source := (q68xRead47.block 9 0x13039f022b022b022b0114001300130013)
private theorem q68xRead48Ok : q68xRead48.Valid 9 Sample.psi := (q68xRead47Ok.block (m:=9) (code:=0x13039f022b022b022b0114001300130013) (by decide +kernel))
private def q68xRead49 : Source := (q68xRead47.block 9 0x1403a0022c022c022c0115001400140014)
private theorem q68xRead49Ok : q68xRead49.Valid 9 Sample.psi := (q68xRead47Ok.block (m:=9) (code:=0x1403a0022c022c022c0115001400140014) (by decide +kernel))
private def q68xRead50 : Source := ((Grid.aux1024.psi.append 256 Grid.aux256.psi).append 512 (Grid.aux512.psi.append 256 Grid.aux768.psi))
private theorem q68xRead50Ok : q68xRead50.Valid 1024 Sample.psi := ((Grid.certified1024.psi.append Grid.certified256.psi).append (Grid.certified512.psi.append Grid.certified768.psi))
private def q68xRead51 : Source := (q68xRead50.block 9 0xbf0375022b022b022b018600bf00bf00bf)
private theorem q68xRead51Ok : q68xRead51.Valid 9 Sample.psi := (q68xRead50Ok.block (m:=9) (code:=0xbf0375022b022b022b018600bf00bf00bf) (by decide +kernel))
private def q68xRead52 : Source := ((Grid.aux1792.psi.append 256 Grid.aux512.psi).append 512 (Grid.aux1024.psi.append 256 Grid.aux1280.psi))
private theorem q68xRead52Ok : q68xRead52.Valid 1024 Sample.psi := ((Grid.certified1792.psi.append Grid.certified512.psi).append (Grid.certified1024.psi.append Grid.certified1280.psi))
private def q68xRead53 : Source := (q68xRead52.block 9 0x9303f502570257025701b9009300930093)
private theorem q68xRead53Ok : q68xRead53.Valid 9 Sample.psi := (q68xRead52Ok.block (m:=9) (code:=0x9303f502570257025701b9009300930093) (by decide +kernel))
private def q68xRead54 : Source := (((Grid.page1024.discount.pull 3 0x2fd7ebf).append 3 (Grid.page0.discount.slice 390 1)).append 4 ((Grid.page512.discount.pull 4 0xba8ac562b).append 4 (Grid.page1024.discount.slice 191 1)))
private theorem q68xRead54Ok : q68xRead54.Valid 9 Sample.v :=
  (((Grid.verified1024.1.pullFull 3 0x2fd7ebf).append (Grid.verified0.1.slice (i:=390) (m:=1) (by decide +kernel))).append ((Grid.verified512.1.pullFull 4 0xba8ac562b).append (Grid.verified1024.1.slice (i:=191) (m:=1) (by decide +kernel))))
private def q68xRead55 : Source := (((Grid.page1536.discount.pull 3 0x64b2592).append 3 (Grid.page512.discount.slice 184 1)).append 4 ((Grid.page1024.discount.pull 4 0xfa158ac56).append 4 (Grid.page1536.discount.slice 402 1)))
private theorem q68xRead55Ok : q68xRead55.Valid 9 Sample.v :=
  (((Grid.verified1536.1.pullFull 3 0x64b2592).append (Grid.verified512.1.slice (i:=184) (m:=1) (by decide +kernel))).append ((Grid.verified1024.1.pullFull 4 0xfa158ac56).append (Grid.verified1536.1.slice (i:=402) (m:=1) (by decide +kernel))))
private def q68xRead56 : Source := (((Grid.page1536.discount.pull 3 0x1dcd860).append 3 (Grid.page512.discount.pull 2 0x3f359)).append 5 ((Grid.page1024.discount.pull 3 0x5883c0c).append 3 (Grid.page1536.discount.slice 182 1)))
private theorem q68xRead56Ok : q68xRead56.Valid 9 Sample.v :=
  (((Grid.verified1536.1.pullFull 3 0x1dcd860).append (Grid.verified512.1.pullFull 2 0x3f359)).append ((Grid.verified1024.1.pullFull 3 0x5883c0c).append (Grid.verified1536.1.slice (i:=182) (m:=1) (by decide +kernel))))
private def q68xRead57 : Source := (((Grid.page2560.discount.append 512 Grid.page1024.discount).append 1024 (Grid.page1536.discount.append 512 Grid.page2048.discount)).append 2048 Grid.page3072.discount)
private theorem q68xRead57Ok : q68xRead57.Valid 2560 Sample.v := (((Grid.verified2560.1.append Grid.verified1024.1).append (Grid.verified1536.1.append Grid.verified2048.1)).append Grid.verified3072.1)
private def q68xRead58 : Source := (q68xRead57.block 9 0x82b07ef05cb05a90584035e017401560137)
private theorem q68xRead58Ok : q68xRead58.Valid 9 Sample.v := (q68xRead57Ok.block (m:=9) (code:=0x82b07ef05cb05a90584035e017401560137) (by decide +kernel))
def q68xInput : Cubes := ⟨⟨⟨packedWord(9,40,288233880845025280,0xc00000000090000000009000000000600000000030000000003000000000300000000018000000000000000000),true⟩,⟨packedWord(9,40,288233983924240384,0xd800000000a800000000a800000000780000000048000000007800000000300000000018000000000000000000),true⟩⟩,⟨⟨packedWord(9,0,288230436624851271,0x0),true⟩,⟨packedWord(9,0,288230452018014061,0x0),true⟩⟩,⟨⟨packedWord(9,42,288232280902598656,0x3a96c0000008c9d0000000bb7c0000002edf0000000bb7c00000000000000003a96c000000ea5b0000003a96c000000),true⟩,⟨packedWord(9,43,288233086141857792,0x464e80000005dbe00000005dbe0000000bb7c000000176f800000000000000001193a00000023274000000464e8000000),true⟩⟩,⟨⟨packedWord(9,0,288231475663339520,0x0),true⟩,⟨packedWord(9,0,288256764430778368,0x0),true⟩⟩⟩
def q68xLeaf : LeafData := ⟨⟨⟨q68xRead2,q68xRead4⟩,⟨⟨packedWord(9,30,288230406216482816,0x30000000800000020000000800000010000000400000010000000000000000000000),true⟩,⟨q68xRead5,q68xRead6⟩⟩,⟨⟨packedWord(9,34,288231832414060544,0x27000000088000000220000000680000001000000004000000010000000024000000000000000),true⟩,⟨q68xRead7,q68xRead8⟩⟩,⟨packedWord(9,0,288246311102838836,0x0),packedWord(9,0,288250367272216987,0x0)⟩,⟨q68xRead10,q68xRead12⟩,⟨⟨q68xRead14,⟨q68xRead16,q68xRead17⟩⟩,⟨q68xRead19,⟨q68xRead21,q68xRead22⟩⟩⟩,⟨q68xRead24,q68xRead26⟩,⟨q68xRead28,q68xRead30⟩,⟨⟨packedWord(9,32,288231476183536601,0x766057d01ae418210904fd5263b002e0ce11c25545809d56c2edf6388f63220),packedWord(9,32,288231476710242611,0x1dad6030dfe9922000000001c6e525d45d77e052d99948a87ec8427b0f9462ae28ebbaf)⟩,⟨packedWord(9,38,288237945995193552,0x3d482a3a1de0dd1f32ffe194fe66ecadd1a32ba51f3338abb2fcb6fae1387fa837528bd8e6254000000000),packedWord(9,39,288240014735618584,0x413c73943c7731856becffc19ca201aac18fde6a8a13de3936f27a45b4c4d8dbca8b45102b479e0000000000)⟩,⟨packedWord(9,39,288230536456389873,0x14450ab8ba6f4d24b754de9a496ea9bd3492dd585156c3a6800000000000000000000000000000),packedWord(9,39,288230579985228111,0x236187a2f0e1a0c3035dc3418606bb86830c0d7c8a2100e4800000000000000000000000000000)⟩,⟨packedWord(9,31,288231445507906910,0xe6af6c0d98d74c000000006e7cd23a1ebfb382c4ca5d90800fbb2af5ca156df8e870),true⟩,⟨packedWord(9,40,288231596278064112,0xbc4572bdc28786a8be5f4a797ad40f4a797ad40f4a797ad40f0000000000bc4572bdc2bc4572bdc2bc4572bdc2),true⟩⟩⟩,⟨⟨q68xRead32,(some ⟨⟨q68xRead34,⟨q68xRead36,q68xRead37⟩⟩,⟨q68xRead16,q68xRead22⟩,⟨⟨q68xRead14,⟨q68xRead16,q68xRead17⟩⟩,⟨q68xRead19,⟨q68xRead21,q68xRead22⟩⟩⟩⟩)⟩,⟨⟨q68xRead39,q68xRead41⟩,⟨q68xRead43,q68xRead44⟩,q68xRead45,q68xRead46,⟨packedWord(9,35,288231493727265531,0x1c4eca04e389d9409cfad7ad6eb44b2b2b73eb5eb5bb01b36dd0e6ea39b6bdca67b1d5),packedWord(9,35,288231497526671832,0x22672179244ce42f25311e3271bfad0ea737f5a1d4e6feb43a9ce73f8b3205ee4af864)⟩,⟨packedWord(9,39,288232513915737373,0x5710a2fefc86462a7e290c8c54fc516f103ce3597715463f42ee2a8c7e85dc5518fd05eab20f3c0000000000),packedWord(9,39,288232513916568661,0x5710a7d25c864631cc510c8c6398a16f10507589771559d092ee2ab3a125dc55674245eab25d5b0000000000)⟩,⟨packedWord(9,39,288232564740531399,0x5dbcdcb60e96767daaff2cecfb55fdba6d88d8a220ca37c366e9b6236285bde3cee785cdf822b28000000000),packedWord(9,39,288232564741402685,0x5dbce20d6396768619432ced0c3285ba6da12f5220ca5523e6e9b684bd45bde41d5505cdf8711e0000000000)⟩⟩,⟨⟨packedWord(9,39,288230536456389873,0x14450ab8ba6f4d24b754de9a496ea9bd3492dd585156c3a6800000000000000000000000000000),packedWord(9,39,288230579985228111,0x236187a2f0e1a0c3035dc3418606bb86830c0d7c8a2100e4800000000000000000000000000000),packedWord(9,39,288230555619104767,0x1a41f8f94e99266512a9324cca25526499944aaa068719e5400000000000000000000000000000),packedWord(9,39,288230555619104768,0x1a41f8f94e99266512a9324cca25526499944aaa068719e5400000000000000000000000000000)⟩,⟨packedWord(9,38,288231122462106259,0x33314e95b5ba1a531a76e8694c69dba1a531a7b41bd67c6c0000000000000000000000000000),packedWord(9,38,288231224096008183,0x34501c26c5c03176181700c5d8605c031761819136124ee00000000000000000000000000000),packedWord(9,38,288231172988996317,0x344836ec95c1f4cede9707d33b7a5c1f4cede9a3fe89aa280000000000000000000000000000),packedWord(9,38,288231172988996318,0x344836ec95c1f4cede9707d33b7a5c1f4cede9a3fe89aa280000000000000000000000000000)⟩,⟨packedWord(9,37,288231257418085538,0x1800d99eec994340fb6cca1a07db5b28677d8473538fae839a9c7d741cd4e3eba076bd8fc7c000000000),packedWord(9,37,288231273355173020,0x1878a7b75da25768afbd12bb457ddee4f7334e9de473c257b93dccd39b23d18de86fe98f688000000000),packedWord(9,37,288231265501975002,0x184a1b8dbd9e49d27bc4f24e93de1d29e143f089d0a9acc5d92eba1d1bfb60371473505c20a000000000),packedWord(9,37,288231265501975003,0x184a1b8dbd9e49d27bc4f24e93de1d29e143f089d0a9acc5d92eba1d1bfb60371473505c20a000000000)⟩,⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,⟨packedWord(9,38,288231233069770428,0x1a4981a1fb6ea75f11822d3bd77e27b3c4a3821a24402e3e9249a8d73c7d242d95e101336cce0000000000),packedWord(9,38,288231290339649121,0x169e6796f663ba629b89f6941b79a747e092751a6b66a22b8482a14180650d7df950d09f3ab20000000000),packedWord(9,38,288231261931656107,0x18a6eee6c36a1c7c26fe15c4cf8c478f1806f55a92d05b4a8d84b9e75c716ff703f0e9ac5e9b0000000000),packedWord(9,38,288231261931656108,0x18a6eee6c36a1c7c26fe15c4cf8c478f1806f55a92d05b4a8d84b9e75c716ff703f0e9ac5e9b0000000000)⟩⟩,⟨packedWord(9,39,288232513915737373,0x5710a2fefc86462a7e290c8c54fc516f103ce3597715463f42ee2a8c7e85dc5518fd05eab20f3c0000000000),packedWord(9,39,288232564741402685,0x5dbce20d6396768619432ced0c3285ba6da12f5220ca5523e6e9b684bd45bde41d5505cdf8711e0000000000),packedWord(9,39,288232539441449468,0x5a8e9ca2958ea958d8631d52b1b0c595ccd17219cdb8780b74fe138200a5cd8a65e6c5dcc7fd3e0000000000),packedWord(9,39,288232539441449469,0x5a8e9ca2958ea958d8631d52b1b0c595ccd17219cdb8780b74fe138200a5cd8a65e6c5dcc7fd3e0000000000)⟩,⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,⟨⟨packedWord(9,0,288246311102838836,0x0),packedWord(9,0,288250367272216987,0x0),packedWord(9,0,288248110210224289,0x0),packedWord(9,0,288248110210224290,0x0)⟩,⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩⟩,(some ⟨⟨⟨q68xRead48,q68xRead49⟩,⟨q68xRead16,q68xRead22⟩,⟨⟨q68xRead14,⟨q68xRead16,q68xRead17⟩⟩,⟨q68xRead19,⟨q68xRead21,q68xRead22⟩⟩⟩,⟨q68xRead51,q68xRead53⟩,⟨packedWord(9,38,288231235930147692,0x2c7f7a7f856adc171c35ab705c70d6adc171c38aa97ee5ac0000000000000000000000000000),packedWord(9,37,288231320615280594,0x4b7561f454c8f9408ca647ca0465323e50232c0c837f6d8000000000000000000000000000)⟩⟩,⟨packedWord(9,39,288232373776758643,0x5be97cffd3994bcbf0a34bc0a80499e57730d5b256059941051d8f5cf8261db352e74626ddc61e8000000000),packedWord(9,39,288232492524376701,0x63885b92f3a8a0daf715617fb3f84221905cb6caeb71b3c1b9968e384a45e76a7b8a45f4fe90cf0000000000),packedWord(9,39,288232431436784901,0x5f948a4323a0a546a47356487555120228185aa29c9d1ea6072af909b6e6053f76870610957e010000000000),packedWord(9,39,288232431436784902,0x5f948a4323a0a546a47356487555120228185aa29c9d1ea6072af909b6e6053f76870610957e010000000000)⟩⟩)⟩
theorem q68xLeafValid : q68xLeaf.Valid 9 := ⟨⟨⟨q68xRead2Ok,q68xRead4Ok⟩,⟨q68xRead5Ok,q68xRead6Ok⟩,⟨q68xRead7Ok,q68xRead8Ok⟩,⟨q68xRead10Ok,q68xRead12Ok⟩,⟨⟨q68xRead14Ok,⟨q68xRead16Ok,q68xRead17Ok⟩⟩,⟨q68xRead19Ok,⟨q68xRead21Ok,q68xRead22Ok⟩⟩⟩,⟨q68xRead24Ok,q68xRead26Ok⟩,⟨q68xRead28Ok,q68xRead30Ok⟩⟩,⟨⟨q68xRead32Ok,(by intro t ht; cases ht; exact ⟨⟨q68xRead34Ok,⟨q68xRead36Ok,q68xRead37Ok⟩⟩,⟨q68xRead16Ok,q68xRead22Ok⟩,⟨⟨q68xRead14Ok,⟨q68xRead16Ok,q68xRead17Ok⟩⟩,⟨q68xRead19Ok,⟨q68xRead21Ok,q68xRead22Ok⟩⟩⟩⟩)⟩,⟨⟨q68xRead39Ok,q68xRead41Ok⟩,⟨q68xRead43Ok,q68xRead44Ok⟩,q68xRead45Ok,q68xRead46Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q68xRead48Ok,q68xRead49Ok⟩,⟨q68xRead16Ok,q68xRead22Ok⟩,⟨⟨q68xRead14Ok,⟨q68xRead16Ok,q68xRead17Ok⟩⟩,⟨q68xRead19Ok,⟨q68xRead21Ok,q68xRead22Ok⟩⟩⟩,⟨q68xRead51Ok,q68xRead53Ok⟩⟩)⟩
def q68xPay : BasicRead := ⟨⟨q68xRead54,q68xRead55⟩,⟨q68xRead56,q68xRead58⟩,(.right ⟨packedWord(9,43,288236598336132328,0x4594b202a1a5e7d8164726bcfb02c8e4ce191e076098bf0c19f1c90fca3bd73c6385caa1a35836256451fe80000000000),packedWord(9,43,288237362878859727,0x62d011be57f8e318da19b51c631b433697b8ee321b59b3f9bc9edd6babbb4b3763ed8a873ef43c6148cc1080000000000)⟩ ⟨⟨packedWord(9,39,288232513915737373,0x5710a2fefc86462a7e290c8c54fc516f103ce3597715463f42ee2a8c7e85dc5518fd05eab20f3c0000000000),packedWord(9,39,288232564741402685,0x5dbce20d6396768619432ced0c3285ba6da12f5220ca5523e6e9b684bd45bde41d5505cdf8711e0000000000)⟩,⟨packedWord(9,36,288230421696917718,0x3175d249a7d42af0b286e22b12692c4442e0d0caace212c4028e1231829b1c537497d626),packedWord(9,38,288230465762288420,0x1f84763b516182eeca45edc2df6d19a9f1a79bcf78a525b40622c677903c701b4c018ed9adf7)⟩⟩),⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩⟩
theorem q68xPayValid : q68xPay.Valid 9 := ⟨⟨q68xRead54Ok,q68xRead55Ok⟩,⟨q68xRead56Ok,q68xRead58Ok⟩⟩
theorem q68xCheck : Mixed.ExactPayment.basic q68xLeaf 9 pMidSix .post q68xInput q68xPay = true := by decide +kernel
theorem q68xDone  : Solved pMidSix .post 1 9 q68xInput := Mixed.ExactPayment.basic_sound q68xLeafValid q68xPayValid q68xCheck
end FreeOrder.FullInfo.Packed.GenSixPost
