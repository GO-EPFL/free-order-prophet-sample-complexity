import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page13
import FreeOrder.FullInfo.PriceGrid.Page17
import FreeOrder.FullInfo.PriceGrid.Page18
import FreeOrder.FullInfo.PriceGrid.Page19
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOneSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q6xRead1 : Source := ((((Grid.page19456.discount.append 512 Grid.page21504.discount).append 1024 (Grid.page24576.discount.append 512 Grid.page36864.discount)).append 2048 ((Grid.page15360.discount.append 512 Grid.page16896.discount).append 1024 (Grid.page19968.discount.append 512 Grid.page20480.discount))).append 4096 Grid.page23040.discount)
private theorem q6xRead1Ok : q6xRead1.Valid 4608 Sample.v := ((((Grid.verified19456.1.append Grid.verified21504.1).append (Grid.verified24576.1.append Grid.verified36864.1)).append ((Grid.verified15360.1.append Grid.verified16896.1).append (Grid.verified19968.1.append Grid.verified20480.1))).append Grid.verified23040.1)
private def q6xRead2 : Source := (q6xRead1.block 12 0x100002000f000c000a000800060004000400040002000080)
private theorem q6xRead2Ok : q6xRead2.Valid 12 Sample.v := (q6xRead1Ok.block (m:=12) (code:=0x100002000f000c000a000800060004000400040002000080) (by decide +kernel))
private def q6xRead3 : Source := ((((Grid.page19968.discount.append 512 Grid.page23040.discount).append 1024 (Grid.page27648.discount.append 512 Grid.page39936.discount)).append 2048 ((Grid.page16896.discount.append 512 Grid.page18432.discount).append 1024 (Grid.page20480.discount.append 512 Grid.page21504.discount))).append 4096 Grid.page24576.discount)
private theorem q6xRead3Ok : q6xRead3.Valid 4608 Sample.v := ((((Grid.verified19968.1.append Grid.verified23040.1).append (Grid.verified27648.1.append Grid.verified39936.1)).append ((Grid.verified16896.1.append Grid.verified18432.1).append (Grid.verified20480.1.append Grid.verified21504.1))).append Grid.verified24576.1)
private def q6xRead4 : Source := (q6xRead3.block 12 0x100002000e000d000a000800060004000400040002000000)
private theorem q6xRead4Ok : q6xRead4.Valid 12 Sample.v := (q6xRead3Ok.block (m:=12) (code:=0x100002000e000d000a000800060004000400040002000000) (by decide +kernel))
private def q6xRead5 : Source := (Grid.page0.discount.pull 12 0x6030180c0582c180c06030180c)
private theorem q6xRead5Ok : q6xRead5.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0x6030180c0582c180c06030180c)
private def q6xRead6 : Source := (Grid.page0.discount.pull 12 0x68341a0d060301a0d068341a0d)
private theorem q6xRead6Ok : q6xRead6.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0x68341a0d060301a0d068341a0d)
private def q6xRead7 : Source := (Grid.page8704.discount.pull 12 0xafd76b7589ac16c360b0582bb56)
private theorem q6xRead7Ok : q6xRead7.Valid 12 Sample.v :=
  (Grid.verified8704.1.pullFull 12 0xafd76b7589ac16c360b0582bb56)
private def q6xRead8 : Source := (Grid.page8704.discount.pull 12 0xb057ab9599b41ac561b0d86bd57)
private theorem q6xRead8Ok : q6xRead8.Valid 12 Sample.v :=
  (Grid.verified8704.1.pullFull 12 0xb057ab9599b41ac561b0d86bd57)
private def q6xRead9 : Source := (((Grid.page19456.discount.append 512 Grid.page20992.discount).append 1024 (Grid.page24064.discount.append 512 Grid.page36352.discount)).append 2048 ((Grid.page14848.discount.append 512 Grid.page16384.discount).append 1024 (Grid.page20480.discount.append 512 Grid.page22528.discount)))
private theorem q6xRead9Ok : q6xRead9.Valid 4096 Sample.v := (((Grid.verified19456.1.append Grid.verified20992.1).append (Grid.verified24064.1.append Grid.verified36352.1)).append ((Grid.verified14848.1.append Grid.verified16384.1).append (Grid.verified20480.1.append Grid.verified22528.1)))
private def q6xRead10 : Source := (q6xRead9.block 12 0xfce03ce0cce01ce0be709e707e705ce05db05e703ce004e)
private theorem q6xRead10Ok : q6xRead10.Valid 12 Sample.v := (q6xRead9Ok.block (m:=12) (code:=0xfce03ce0cce01ce0be709e707e705ce05db05e703ce004e) (by decide +kernel))
private def q6xRead11 : Source := ((((Grid.page19456.discount.append 512 Grid.page22528.discount).append 1024 (Grid.page27136.discount.append 512 Grid.page39424.discount)).append 2048 ((Grid.page16384.discount.append 512 Grid.page17920.discount).append 1024 (Grid.page20480.discount.append 512 Grid.page20992.discount))).append 4096 Grid.page24064.discount)
private theorem q6xRead11Ok : q6xRead11.Valid 4608 Sample.v := ((((Grid.verified19456.1.append Grid.verified22528.1).append (Grid.verified27136.1.append Grid.verified39424.1)).append ((Grid.verified16384.1.append Grid.verified17920.1).append (Grid.verified20480.1.append Grid.verified20992.1))).append Grid.verified24064.1)
private def q6xRead12 : Source := (q6xRead11.block 12 0x11f403f40ff40cf40bf509f507f405ed05f305f403f301f4)
private theorem q6xRead12Ok : q6xRead12.Valid 12 Sample.v := (q6xRead11Ok.block (m:=12) (code:=0x11f403f40ff40cf40bf509f507f405ed05f305f403f301f4) (by decide +kernel))
private def q6xRead13 : Source := (Grid.aux0.phi.pull 12 0x6030180c0582c181206030180c)
private theorem q6xRead13Ok : q6xRead13.Valid 12 Sample.phi :=
  (Grid.certified0.phi.short 12 0x6030180c0582c181206030180c (by decide +kernel))
private def q6xRead14 : Source := (Grid.aux0.dphi.pull 12 0x6030180c0582c181206030180c)
private theorem q6xRead14Ok : q6xRead14.Valid 12 Sample.dphi :=
  (Grid.certified0.dphi.short 12 0x6030180c0582c181206030180c (by decide +kernel))
private def q6xRead15 : Source := (Grid.aux0.dphi.pull 12 0x68341a0d060301a13068341a0d)
private theorem q6xRead15Ok : q6xRead15.Valid 12 Sample.dphi :=
  (Grid.certified0.dphi.short 12 0x68341a0d060301a13068341a0d (by decide +kernel))
private def q6xRead16 : Source := (Grid.aux0.phi.pull 12 0x188c462310c0603031120606231)
private theorem q6xRead16Ok : q6xRead16.Valid 12 Sample.phi :=
  (Grid.certified0.phi.short 12 0x188c462310c0603031120606231 (by decide +kernel))
private def q6xRead17 : Source := (Grid.aux0.dphi.pull 12 0x188c462310c0603031120606231)
private theorem q6xRead17Ok : q6xRead17.Valid 12 Sample.dphi :=
  (Grid.certified0.dphi.short 12 0x188c462310c0603031120606231 (by decide +kernel))
private def q6xRead18 : Source := (Grid.aux0.dphi.pull 12 0x190c864320c8643232128646432)
private theorem q6xRead18Ok : q6xRead18.Valid 12 Sample.dphi :=
  (Grid.certified0.dphi.short 12 0x190c864320c8643232128646432 (by decide +kernel))
private def q6xRead19 : Source := (Grid.aux0.sinc.pull 12 0x6030180c0582c181206030180c)
private theorem q6xRead19Ok : q6xRead19.Valid 12 Sample.sinc :=
  (Grid.certified0.sinc.short 12 0x6030180c0582c181206030180c (by decide +kernel))
private def q6xRead20 : Source := (Grid.aux0.sinc.pull 12 0x190c864320c8643232128646432)
private theorem q6xRead20Ok : q6xRead20.Valid 12 Sample.sinc :=
  (Grid.certified0.sinc.short 12 0x190c864320c8643232128646432 (by decide +kernel))
private def q6xRead21 : Source := (Grid.aux0.th.pull 12 0x6030180c0582c181206030180c)
private theorem q6xRead21Ok : q6xRead21.Valid 12 Sample.th :=
  (Grid.certified0.th.short 12 0x6030180c0582c181206030180c (by decide +kernel))
private def q6xRead22 : Source := (Grid.aux0.th.pull 12 0x190c864320c8643232128646432)
private theorem q6xRead22Ok : q6xRead22.Valid 12 Sample.th :=
  (Grid.certified0.th.short 12 0x190c864320c8643232128646432 (by decide +kernel))
private def q6xRead23 : Source := ((((Grid.page19456.discount.append 512 Grid.page22016.discount).append 1024 (Grid.page26112.discount.append 512 Grid.page38400.discount)).append 2048 ((Grid.page15872.discount.append 512 Grid.page17408.discount).append 1024 (Grid.page19968.discount.append 512 Grid.page20992.discount))).append 4096 Grid.page23552.discount)
private theorem q6xRead23Ok : q6xRead23.Valid 4608 Sample.v := ((((Grid.verified19456.1.append Grid.verified22016.1).append (Grid.verified26112.1.append Grid.verified38400.1)).append ((Grid.verified15872.1.append Grid.verified17408.1).append (Grid.verified19968.1.append Grid.verified20992.1))).append Grid.verified23552.1)
private def q6xRead24 : Source := (q6xRead23.block 12 0x110003000e800d800b000900060004000400040003000140)
private theorem q6xRead24Ok : q6xRead24.Valid 12 Sample.v := (q6xRead23Ok.block (m:=12) (code:=0x110003000e800d800b000900060004000400040003000140) (by decide +kernel))
private def q6xRead25 : Source := (Grid.aux0.phi.pull 12 0xb0582c16068341a200b8343616)
private theorem q6xRead25Ok : q6xRead25.Valid 12 Sample.phi :=
  (Grid.certified0.phi.short 12 0xb0582c16068341a200b8343616 (by decide +kernel))
private def q6xRead26 : Source := (Grid.aux0.dphi.pull 12 0xb0582c16068341a200b8343616)
private theorem q6xRead26Ok : q6xRead26.Valid 12 Sample.dphi :=
  (Grid.certified0.dphi.short 12 0xb0582c16068341a200b8343616 (by decide +kernel))
private def q6xRead27 : Source := (Grid.aux0.dphi.pull 12 0xb85c2e17070381c210c0383817)
private theorem q6xRead27Ok : q6xRead27.Valid 12 Sample.dphi :=
  (Grid.certified0.dphi.short 12 0xb85c2e17070381c210c0383817 (by decide +kernel))
private def q6xRead28 : Source := ((((Grid.page19456.price.append 512 Grid.page21504.price).append 1024 (Grid.page24576.price.append 512 Grid.page36864.price)).append 2048 ((Grid.page15360.price.append 512 Grid.page16896.price).append 1024 (Grid.page19968.price.append 512 Grid.page20480.price))).append 4096 Grid.page23040.price)
private theorem q6xRead28Ok : q6xRead28.Valid 4608 Sample.U := ((((Grid.verified19456.2.append Grid.verified21504.2).append (Grid.verified24576.2.append Grid.verified36864.2)).append ((Grid.verified15360.2.append Grid.verified16896.2).append (Grid.verified19968.2.append Grid.verified20480.2))).append Grid.verified23040.2)
private def q6xRead29 : Source := (q6xRead28.block 12 0x100002000f000c000a000800060004000400040002000080)
private theorem q6xRead29Ok : q6xRead29.Valid 12 Sample.U := (q6xRead28Ok.block (m:=12) (code:=0x100002000f000c000a000800060004000400040002000080) (by decide +kernel))
private def q6xRead30 : Source := ((((Grid.page19968.price.append 512 Grid.page23040.price).append 1024 (Grid.page27648.price.append 512 Grid.page39936.price)).append 2048 ((Grid.page16896.price.append 512 Grid.page18432.price).append 1024 (Grid.page20480.price.append 512 Grid.page21504.price))).append 4096 Grid.page24576.price)
private theorem q6xRead30Ok : q6xRead30.Valid 4608 Sample.U := ((((Grid.verified19968.2.append Grid.verified23040.2).append (Grid.verified27648.2.append Grid.verified39936.2)).append ((Grid.verified16896.2.append Grid.verified18432.2).append (Grid.verified20480.2.append Grid.verified21504.2))).append Grid.verified24576.2)
private def q6xRead31 : Source := (q6xRead30.block 12 0x100102010e010d010a010801060104010401040102010001)
private theorem q6xRead31Ok : q6xRead31.Valid 12 Sample.U := (q6xRead30Ok.block (m:=12) (code:=0x100102010e010d010a010801060104010401040102010001) (by decide +kernel))
private def q6xRead32 : Source := ((((Grid.page19456.price.append 512 Grid.page22016.price).append 1024 (Grid.page26112.price.append 512 Grid.page38400.price)).append 2048 ((Grid.page15872.price.append 512 Grid.page17408.price).append 1024 (Grid.page19968.price.append 512 Grid.page20992.price))).append 4096 Grid.page23552.price)
private theorem q6xRead32Ok : q6xRead32.Valid 4608 Sample.U := ((((Grid.verified19456.2.append Grid.verified22016.2).append (Grid.verified26112.2.append Grid.verified38400.2)).append ((Grid.verified15872.2.append Grid.verified17408.2).append (Grid.verified19968.2.append Grid.verified20992.2))).append Grid.verified23552.2)
private def q6xRead33 : Source := (q6xRead32.block 12 0x110003000e800d800b000900060004000400040003000140)
private theorem q6xRead33Ok : q6xRead33.Valid 12 Sample.U := (q6xRead32Ok.block (m:=12) (code:=0x110003000e800d800b000900060004000400040003000140) (by decide +kernel))
private def q6xRead34 : Source := (q6xRead32.block 12 0x110103010e810d810b010901060104010401040103010141)
private theorem q6xRead34Ok : q6xRead34.Valid 12 Sample.U := (q6xRead32Ok.block (m:=12) (code:=0x110103010e810d810b010901060104010401040103010141) (by decide +kernel))
private def q6xRead35 : Source := (Grid.page0.discount.pull 12 0x1e8f0763a0d064805a238fcac39)
private theorem q6xRead35Ok : q6xRead35.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0x1e8f0763a0d064805a238fcac39)
private def q6xRead36 : Source := (Grid.page0.discount.pull 12 0x28140a05028100a08028141005)
private theorem q6xRead36Ok : q6xRead36.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0x28140a05028100a08028141005)
private def q6xRead37 : Source := (Grid.aux0.psi.pull 12 0xb0582c16068341a200b8343616)
private theorem q6xRead37Ok : q6xRead37.Valid 12 Sample.psi :=
  (Grid.certified0.psi.short 12 0xb0582c16068341a200b8343616 (by decide +kernel))
private def q6xRead38 : Source := (Grid.aux0.psi.pull 12 0xb85c2e17070381c210c0383817)
private theorem q6xRead38Ok : q6xRead38.Valid 12 Sample.psi :=
  (Grid.certified0.psi.short 12 0xb85c2e17070381c210c0383817 (by decide +kernel))
private def q6xRead39 : Source := (Grid.aux0.psi.pull 12 0x6030180c0582c181206030180c)
private theorem q6xRead39Ok : q6xRead39.Valid 12 Sample.psi :=
  (Grid.certified0.psi.short 12 0x6030180c0582c181206030180c (by decide +kernel))
private def q6xRead40 : Source := (Grid.aux0.psi.pull 12 0x190c864320c8643232128646432)
private theorem q6xRead40Ok : q6xRead40.Valid 12 Sample.psi :=
  (Grid.certified0.psi.short 12 0x190c864320c8643232128646432 (by decide +kernel))
private def q6xRead41 : Source := (Grid.page0.discount.pull 12 0x6030180c0582c181206030180c)
private theorem q6xRead41Ok : q6xRead41.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0x6030180c0582c181206030180c)
private def q6xRead42 : Source := (Grid.page0.discount.pull 12 0x188c462310c0603031120606231)
private theorem q6xRead42Ok : q6xRead42.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0x188c462310c0603031120606231)
private def q6xRead43 : Source := (Grid.page0.discount.pull 12 0xd868341a0b854382a0d86c4419)
private theorem q6xRead43Ok : q6xRead43.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0xd868341a0b854382a0d86c4419)
private def q6xRead44 : Source := (Grid.page0.discount.pull 12 0x389c0dc6d198c8b69037965186c)
private theorem q6xRead44Ok : q6xRead44.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0x389c0dc6d198c8b69037965186c)
def q6xInput : Cubes := ⟨⟨⟨packedWord(12,43,288234499320315904,0x3c00000000060000000000a800000000120000000000c00000000000000000002a000000000240000000004800000000090000000000c00000000010800000000),true⟩,⟨packedWord(12,43,288234911637176320,0x3c0000000006000000000090000000000f0000000000c00000000000000000002d0000000002a00000000054000000000a8000000000c0000000000c000000000),true⟩⟩,⟨⟨packedWord(12,0,288230382748781510,0x0),true⟩,⟨packedWord(12,0,288230389345851278,0x0),true⟩⟩,⟨⟨packedWord(12,40,288230376151711744,0x4000000000c0000000008000000000000000000080000000000000000000),true⟩,⟨packedWord(12,40,288230925907525632,0x800000000080000000008000000000800000000000000000000000000000000000000080000000004000000000000000000080000000008000000000),true⟩⟩,⟨⟨packedWord(12,40,288230376151711744,0xc00000000080000000008000000000e000000000c0000000000000000000),true⟩,⟨packedWord(12,40,288230925907525632,0x800000000040000000004000000000800000000080000000000000000000),true⟩⟩⟩
def q6xLeaf : LeafData := ⟨⟨⟨q6xRead2,q6xRead4⟩,⟨⟨packedWord(12,29,288230379104501760,0x800000040000002000000100000000000000000000020000001000000080000004000000200000010000000),true⟩,⟨q6xRead5,q6xRead6⟩⟩,⟨⟨packedWord(12,35,288232782675574784,0xb40000001600000002b0000000530000000600000000000000002e00000005b0000000b600000016c0000002c0000000510000000),true⟩,⟨q6xRead7,q6xRead8⟩⟩,⟨packedWord(12,0,288322002120688299,0x0),packedWord(12,0,288413628089692633,0x0)⟩,⟨q6xRead10,q6xRead12⟩,⟨⟨q6xRead13,⟨q6xRead14,q6xRead15⟩⟩,⟨q6xRead16,⟨q6xRead17,q6xRead18⟩⟩⟩,⟨q6xRead19,q6xRead20⟩,⟨q6xRead21,q6xRead22⟩,⟨⟨packedWord(12,29,288231475663343278,0x33d0df836dd1143a14f882a41aa9410e986c4df96e8000000001726c900b8a7e005c509c1b6f8563d7c516),packedWord(12,30,288231475663356469,0x37d15f41d8f6270ac120383e9947a4554161a4b43d5100000000069542a01a2c9e006811bd0763d89c4b8344c)⟩,⟨packedWord(12,40,288275191354415545,0xd179cb5049bfda4ea5e0b4411e17b4a64a0425094cbd1e813e0000000000f70943f2c9dd9cfab890ddb1741cccddc5dde0cfbfda4ea5e09e45fc8b5e),packedWord(12,41,288320663858514258,0x9150b97c84c2a205d0fa5cf390170b2d097106a05357663a9bd00000000002acdf0e42613e8d37c3719f4b71c421cfa5d902dd2150d6bc7aab4f0f24ab9)⟩,⟨packedWord(12,41,288231475663339520,0x800000000040000000002000000000000000000002aaaaaaaaac000000000000000000000000000000),packedWord(12,42,288231842167215446,0xb0cf87da002c33e1f6800b0cf87da002c33e1f6800c8a45624237229158908daaaaaaaaaa800000000002aaaaaaaaaac33e1f68002aaaaaaaaaac33e1f6800)⟩,⟨packedWord(12,29,288231472359850384,0x37a66483af130c2ae34dc1f34725451d979492d64e00000000034818e01a187980cf834c1d7898625a46b9),true⟩,⟨packedWord(12,38,288230925907331196,0xd413c7e583504f1f960d413c7e583504f1f960000001ea58000007a960000000003504ecab1f7311bfd65c000000000d413c7e583504f1f960),true⟩⟩⟩,⟨⟨q6xRead24,(some ⟨⟨q6xRead25,⟨q6xRead26,q6xRead27⟩⟩,⟨q6xRead14,q6xRead18⟩,⟨⟨q6xRead13,⟨q6xRead14,q6xRead15⟩⟩,⟨q6xRead16,⟨q6xRead17,q6xRead18⟩⟩⟩⟩)⟩,⟨⟨q6xRead29,q6xRead31⟩,⟨q6xRead33,q6xRead34⟩,q6xRead35,q6xRead36,⟨packedWord(12,35,288231475727438913,0x13e0fa3683a5941884aaf28b8699da5630c5b8cb5dab0c37e3ae800000000049010c5f0920218be12404317c74b283109f46716db),packedWord(12,35,288231475799046800,0x1ca40c30a54681cc44ccb05fb89f02273b485935dc67889292c440000000009ac32ca313586594626b0cb28ca8d03988a221c7f94)⟩,⟨packedWord(12,40,288232802267141169,0x87c2ef0693771842098f6d0d9bbbd061bee5ff36266f2ba7880000000000b6159f858e9488fe4b9b9488fe4b9b9488fe4b9b771842098f5b972317c4),packedWord(12,40,288232802268211837,0x87c2f7d280771849a7036d0da2a68a61beec23da266f2df4070000000000b615abc069948908044894890804489489080448771849a7035b9728d1fb)⟩,⟨packedWord(12,40,288232967341071061,0x6e19d247db6153c3138050a9162941469e6fe51c20939d2dc4000000000090f9f74b227ef1db3a477ef1db3a477ef1db3a476153c313803b4fba32a8),packedWord(12,40,288232967342292384,0x6e19d9b4096153c992ee50a91b7a35469e74835820939f3ee3000000000090fa01537c7ef1e3e52f7ef1e3e52f7ef1e3e52f6153c992ee3b4fbe0acd)⟩⟩,⟨⟨packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩,⟨packedWord(12,33,288231462625652233,0xc11e336a608f19b530478cda80000000060459ac5e08f19b500000000000000000),packedWord(12,31,288231470737702563,0xcc4dab5d989b56bb3136ad76626d5aeec1fdccfd83fb99f3136ad700000000c3244d23989b56bb0c91348e626d5ae),packedWord(12,33,288231467072339576,0x4998ddcd24cc6ee69266377349331bb9a95a676544ad33b2a2473f396c0000000048be24e74955c15449152ab5e9331bb9a),packedWord(12,33,288231467072339577,0x4998ddcd24cc6ee69266377349331bb9a95a676544ad33b2a2473f396c0000000048be24e74955c15449152ab5e9331bb9a)⟩,⟨packedWord(12,37,288231339700376591,0xd1df3ad765f5e65be92c944ab06d4714ae3d54831612050000000003eef110c65be79f626ddf3cfb136ef9e7d89b6faf32df49364a879e5),packedWord(12,37,288231378458645497,0x970b994d7c4d6ec92c5da2da7952d43f927233514a84150000000002d15dfaea54d8a7944ba6c53ca25d3629e512e26b764962b6b1eb4f0),packedWord(12,37,288231360511566610,0xb264d8b3d5131e1532e4823b138908f7699313e14be87c800000000355c7dbead83877d4a1c1c3bea50e0e1df5286898f0a996f15641772),packedWord(12,37,288231360511566611,0xb264d8b3d5131e1532e4823b138908f7699313e14be87c800000000355c7dbead83877d4a1c1c3bea50e0e1df5286898f0a996f15641772)⟩,⟨packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩,⟨packedWord(12,34,288231462884585077,0x838a6ab11a39122c3575d50ea909174be43b1186a1400000000bd684954e57a0950fa00411666a88cc67568e448b0cd8b0b28f),packedWord(12,32,288231471700391070,0xc492f765b28e4ee4985b7600871748c549aea86700000000eb414ae2b2b5a57bc5dd7dd4d97b3e07763e35987246a2b5),packedWord(12,33,288231467959669585,0xa8c0db4146931717dc21d1536b0fb88424772aa7c800000003922e1f6369a0a6b5c2bbf68ce86a397bdec155c808695a79c),packedWord(12,33,288231467959669586,0xa8c0db4146931717dc21d1536b0fb88424772aa7c800000003922e1f6369a0a6b5c2bbf68ce86a397bdec155c808695a79c)⟩⟩,⟨packedWord(12,40,288232802267141169,0x87c2ef0693771842098f6d0d9bbbd061bee5ff36266f2ba7880000000000b6159f858e9488fe4b9b9488fe4b9b9488fe4b9b771842098f5b972317c4),packedWord(12,40,288232967342292384,0x6e19d9b4096153c992ee50a91b7a35469e74835820939f3ee3000000000090fa01537c7ef1e3e52f7ef1e3e52f7ef1e3e52f6153c992ee3b4fbe0acd),packedWord(12,40,288232887857604734,0x7aa8604f076c096141f35e4c6fc68153a2a410cb2389d8fa2d0000000000a2edde45258a40ca4f6c8a40ca4f6c8a40ca4f6c6c096141f34ac86fd76f),packedWord(12,40,288232887857604735,0x7aa8604f076c096141f35e4c6fc68153a2a410cb2389d8fa2d0000000000a2edde45258a40ca4f6c8a40ca4f6c8a40ca4f6c6c096141f34ac86fd76f)⟩,⟨packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩,⟨⟨packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩,⟨packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩,packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩⟩,(some ⟨⟨⟨q6xRead37,q6xRead38⟩,⟨q6xRead14,q6xRead18⟩,⟨⟨q6xRead13,⟨q6xRead14,q6xRead15⟩⟩,⟨q6xRead16,⟨q6xRead17,q6xRead18⟩⟩⟩,⟨q6xRead39,q6xRead40⟩,⟨packedWord(12,32,288231469079455980,0xc404a310c404a310c404a3100000000061f5baedc404a3100000000000000000),packedWord(12,30,288231473191310809,0xcd91a4973646925cd91a4973646925ed89f5dfb627d77cd91a4940000000c45cb40f3646925c45cb40f3646925)⟩⟩,⟨packedWord(12,40,288232786151047910,0x8a3f04905b792bfaebfb700fd3d6eb64a801d3ca27128d88050000000000b99df7fa6795244a1dc59531197383953de0e0be792c6dca855ecfcdf551),packedWord(12,40,288232996962490504,0x69575867265d40e554974a9cc05bb540aeb0f6f31f60d8d10700000000008a83f69ef67dedf794327ded80a9ea7ded35faeb5d32e5033334b34f7828),packedWord(12,40,288232887139839993,0x7abac5d3ea6c14547dbc5e50cd3cac53a2295385239063d15f0000000000a317e63bd08a552a86418a5b93f5cb8a620e822e6c0dc5c9b54ac41bf230),packedWord(12,40,288232887139839994,0x7abac5d3ea6c14547dbc5e50cd3cac53a2295385239063d15f0000000000a317e63bd08a552a86418a5b93f5cb8a620e822e6c0dc5c9b54ac41bf230)⟩⟩)⟩
theorem q6xLeafValid : q6xLeaf.Valid 12 := ⟨⟨⟨q6xRead2Ok,q6xRead4Ok⟩,⟨q6xRead5Ok,q6xRead6Ok⟩,⟨q6xRead7Ok,q6xRead8Ok⟩,⟨q6xRead10Ok,q6xRead12Ok⟩,⟨⟨q6xRead13Ok,⟨q6xRead14Ok,q6xRead15Ok⟩⟩,⟨q6xRead16Ok,⟨q6xRead17Ok,q6xRead18Ok⟩⟩⟩,⟨q6xRead19Ok,q6xRead20Ok⟩,⟨q6xRead21Ok,q6xRead22Ok⟩⟩,⟨⟨q6xRead24Ok,(by intro t ht; cases ht; exact ⟨⟨q6xRead25Ok,⟨q6xRead26Ok,q6xRead27Ok⟩⟩,⟨q6xRead14Ok,q6xRead18Ok⟩,⟨⟨q6xRead13Ok,⟨q6xRead14Ok,q6xRead15Ok⟩⟩,⟨q6xRead16Ok,⟨q6xRead17Ok,q6xRead18Ok⟩⟩⟩⟩)⟩,⟨⟨q6xRead29Ok,q6xRead31Ok⟩,⟨q6xRead33Ok,q6xRead34Ok⟩,q6xRead35Ok,q6xRead36Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q6xRead37Ok,q6xRead38Ok⟩,⟨q6xRead14Ok,q6xRead18Ok⟩,⟨⟨q6xRead13Ok,⟨q6xRead14Ok,q6xRead15Ok⟩⟩,⟨q6xRead16Ok,⟨q6xRead17Ok,q6xRead18Ok⟩⟩⟩,⟨q6xRead39Ok,q6xRead40Ok⟩⟩)⟩
def q6xPay : BasicRead := ⟨⟨q6xRead41,q6xRead42⟩,⟨q6xRead43,q6xRead44⟩,(.left ⟨packedWord(12,38,288230488962626202,0x421cbb822d36f2dd8f05b202dc25d8a793fa937d3160b88a4dbb626c00000000000bbae667d72ee2e1a3c0bb89e429a4dbd5046f5aaf1c244d),packedWord(12,38,288230498416349486,0x453bf1e9cd4aae868ad5a310dccb5895dc97e28ad874637e990e846760000000000e648a7723397bdb1db8e596495de52aba1a2b59ab70f6c3)⟩ ⟨⟨packedWord(12,38,288231358078241078,0x16be033a1857704592b152c432f9c50f085b780b60195b2c00000000017f9409b3e43fe35e7c17ab997aa85cf8b6aba90fadf3dc04e9137ce2),packedWord(12,40,288231383497485510,0x45ae6f353645ae65a46f45ae57b97c45ae4e8bc000001568ae00000000004568290d5aa8711cfe155e16fc8cea4534c3d05aa7db07954845ae43796f)⟩,⟨packedWord(12,39,288231002106420099,0x770208ef12e23e4f92c9b799a8a9bb53bb323d2b82d03f12969151692d26209d86af083120ac64608a73442cf9c01da3b00000000003454dfe74b),packedWord(12,37,288231354238612936,0x7e28c8332bc3d8662edc72ee0062dd44b377669b90f165b5a8ae16368bddfeeda4517bbffc8839824ebc444df3650000000000d5c178d75)⟩⟩ ⟨⟨packedWord(12,38,288231391644136461,0xbd9533a682ec56cee50c0fe1e20c2d8afefd60e262793d000000000006296c94563b666b07e088998a1f82a1c50639925bff03402d46b47f7),packedWord(12,41,288231431775903746,0x3d028c9b051f79e8e54d8fedf7302308187e9831100000000000042300c0d4c5c24683d99b21119e8e5a971851df9d6c6d33123616cff61a8823238fc2c)⟩,⟨packedWord(12,40,288230699503290055,0x6b374bf35e660fb7f91d63727865aa607e85af069f95f1f9679d33a0561d87caa1c1ce0b430e97a1544ecf951e7043e036dc00000000005f1a4e13de),packedWord(12,37,288231343946229563,0x89cb0273ac1b3f2b7adef187ff52f077403df6d5718765b7f3fadcfecbcb524424de24445396052b3b1cac48f6804000000000e7df427c8)⟩⟩ ⟨⟨packedWord(12,37,288231547764856240,0x32586a9039515e64f2497e04cbc83d791f05fd736b6d9e4933de8580eb26bb321a536f3d750000000001b3a53b76f2dafecd3436a1effbc),packedWord(12,41,288231719682688834,0x7bfd5042c740234f0c1b20272caa7590520a74e090000000000001d59d29718455657f25b4d7d8d3add58676fb5abbdf4760d9769afb1a75b044fc0f7e0)⟩,⟨packedWord(12,40,288230653793981007,0x3bf33426b635557ae6ef32c98056ea2f61247f3c9794807ef493dac95668673704384c06c12b7e74149ef25de142840410e200000000002e4cbe0dff),packedWord(12,37,288231311675292022,0x87e82fbce3feac13435d6231cbb0e2feb1d62350ca72839fdb1188db10ee83fb25615e97f2a22b087dbcc39afdce8000000000d7d3997cb)⟩⟩),⟨packedWord(12,47,288322552970103543,0xa6aa45ac458b4d548b588b169aa916b1162800000000000378df4b7a5614d548b588b1400000000000000000000000),packedWord(12,47,288322552970103544,0xa6aa45ac458b4d548b588b169aa916b1162800000000000378df4b7a5614d548b588b1400000000000000000000000)⟩,⟨packedWord(12,53,288277128573317175,0x756026c307c382502e4244e9280e6ed8395b0c005873fc08d643009ac6183b5ff00000000000003ef91fa5330cd2168e85db670960b4742edb384b05a3a176d9c258128172122749404cbb73ce6a1f),packedWord(12,53,288277128573317176,0x756026c307c382502e4244e9280e6ed8395b0c005873fc08d643009ac6183b5ff00000000000003ef91fa5330cd2168e85db670960b4742edb384b05a3a176d9c258128172122749404cbb73ce6a1f)⟩⟩
theorem q6xPayValid : q6xPay.Valid 12 := ⟨⟨q6xRead41Ok,q6xRead42Ok⟩,⟨q6xRead43Ok,q6xRead44Ok⟩⟩
theorem q6xCheck : Mixed.Tiny.basic q6xLeaf 12 pMiddleOne .small q6xInput q6xPay = true := by decide +kernel
theorem q6xDone  : Solved pMiddleOne .small 1 12 q6xInput := Mixed.Tiny.basic_sound q6xLeafValid q6xPayValid q6xCheck
end FreeOrder.FullInfo.Packed.GenOneSmall
