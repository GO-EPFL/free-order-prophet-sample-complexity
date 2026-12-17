import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOnePost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q29xRead1 : Source := (((Grid.page18432.discount.append 512 Grid.page19968.discount).append 1024 (Grid.page20480.discount.append 512 Grid.page21504.discount)).append 2048 Grid.page22016.discount)
private theorem q29xRead1Ok : q29xRead1.Valid 2560 Sample.v := (((Grid.verified18432.1.append Grid.verified19968.1).append (Grid.verified20480.1.append Grid.verified21504.1)).append Grid.verified22016.1)
private def q29xRead2 : Source := (q29xRead1.block 6 0x90006000600050002000000)
private theorem q29xRead2Ok : q29xRead2.Valid 6 Sample.v := (q29xRead1Ok.block (m:=6) (code:=0x90006000600050002000000) (by decide +kernel))
private def q29xRead3 : Source := (((Grid.page19968.discount.append 512 Grid.page21504.discount).append 1024 (Grid.page24576.discount.append 512 Grid.page22016.discount)).append 2048 Grid.page23040.discount)
private theorem q29xRead3Ok : q29xRead3.Valid 2560 Sample.v := (((Grid.verified19968.1.append Grid.verified21504.1).append (Grid.verified24576.1.append Grid.verified22016.1)).append Grid.verified23040.1)
private def q29xRead4 : Source := (q29xRead3.block 6 0x80007000400020002000000)
private theorem q29xRead4Ok : q29xRead4.Valid 6 Sample.v := (q29xRead3Ok.block (m:=6) (code:=0x80007000400020002000000) (by decide +kernel))
private def q29xRead5 : Source := (Grid.page0.discount.pull 6 0x180c060301812)
private theorem q29xRead5Ok : q29xRead5.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x180c060301812)
private def q29xRead6 : Source := (Grid.page0.discount.pull 6 0x1a0d068341a13)
private theorem q29xRead6Ok : q29xRead6.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x1a0d068341a13)
private def q29xRead7 : Source := (Grid.page8704.discount.pull 6 0x2bd5daed6eb14d)
private theorem q29xRead7Ok : q29xRead7.Valid 6 Sample.v :=
  (Grid.verified8704.1.pullFull 6 0x2bd5daed6eb14d)
private def q29xRead8 : Source := (Grid.page8704.discount.pull 6 0x2bf5eaf572b34e)
private theorem q29xRead8Ok : q29xRead8.Valid 6 Sample.v :=
  (Grid.verified8704.1.pullFull 6 0x2bf5eaf572b34e)
private def q29xRead9 : Source := (((Grid.page17920.discount.append 512 Grid.page19456.discount).append 1024 (Grid.page19968.discount.append 512 Grid.page20992.discount)).append 2048 (Grid.page20480.discount.append 512 Grid.page21504.discount))
private theorem q29xRead9Ok : q29xRead9.Valid 3072 Sample.v := (((Grid.verified17920.1.append Grid.verified19456.1).append (Grid.verified19968.1.append Grid.verified20992.1)).append (Grid.verified20480.1.append Grid.verified21504.1))
private def q29xRead10 : Source := (q29xRead9.block 6 0xa8e098e0786048e02ae00ae)
private theorem q29xRead10Ok : q29xRead10.Valid 6 Sample.v := (q29xRead9Ok.block (m:=6) (code:=0xa8e098e0786048e02ae00ae) (by decide +kernel))
private def q29xRead11 : Source := (((Grid.page19456.discount.append 512 Grid.page20992.discount).append 1024 (Grid.page24064.discount.append 512 Grid.page22016.discount)).append 2048 Grid.page22528.discount)
private theorem q29xRead11Ok : q29xRead11.Valid 2560 Sample.v := (((Grid.verified19456.1.append Grid.verified20992.1).append (Grid.verified24064.1.append Grid.verified22016.1)).append Grid.verified22528.1)
private def q29xRead12 : Source := (q29xRead11.block 6 0x957065705e70357039f01db)
private theorem q29xRead12Ok : q29xRead12.Valid 6 Sample.v := (q29xRead11Ok.block (m:=6) (code:=0x957065705e70357039f01db) (by decide +kernel))
private def q29xRead13 : Source := (Grid.aux0.phi.pull 6 0x150a80c2a0c024)
private theorem q29xRead13Ok : q29xRead13.Valid 6 Sample.phi :=
  (Grid.certified0.phi.short 6 0x150a80c2a0c024 (by decide +kernel))
private def q29xRead14 : Source := (Grid.aux0.dphi.pull 6 0x150a80c2a0c024)
private theorem q29xRead14Ok : q29xRead14.Valid 6 Sample.dphi :=
  (Grid.certified0.dphi.short 6 0x150a80c2a0c024 (by decide +kernel))
private def q29xRead15 : Source := (Grid.aux0.dphi.pull 6 0x152a90caa4c225)
private theorem q29xRead15Ok : q29xRead15.Valid 6 Sample.dphi :=
  (Grid.certified0.dphi.short 6 0x152a90caa4c225 (by decide +kernel))
private def q29xRead16 : Source := (((Grid.aux256.phi.pull 2 0xa251).append 2 (Grid.aux512.phi.slice 113 1)).append 3 ((Grid.aux0.phi.slice 121 1).append 1 (Grid.aux512.phi.pull 2 0xe271)))
private theorem q29xRead16Ok : q29xRead16.Valid 6 Sample.phi :=
  (((Grid.certified256.phi.short 2 0xa251 (by decide +kernel)).append (Grid.certified512.phi.slice (i:=113) (m:=1) (by decide +kernel))).append ((Grid.certified0.phi.slice (i:=121) (m:=1) (by decide +kernel)).append (Grid.certified512.phi.short 2 0xe271 (by decide +kernel))))
private def q29xRead17 : Source := (((Grid.aux256.dphi.pull 2 0xa251).append 2 (Grid.aux512.dphi.slice 113 1)).append 3 ((Grid.aux0.dphi.slice 121 1).append 1 (Grid.aux512.dphi.pull 2 0xe271)))
private theorem q29xRead17Ok : q29xRead17.Valid 6 Sample.dphi :=
  (((Grid.certified256.dphi.short 2 0xa251 (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=113) (m:=1) (by decide +kernel))).append ((Grid.certified0.dphi.slice (i:=121) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.short 2 0xe271 (by decide +kernel))))
private def q29xRead18 : Source := (((Grid.aux256.dphi.pull 2 0xa452).append 2 (Grid.aux512.dphi.slice 114 1)).append 3 ((Grid.aux0.dphi.slice 122 1).append 1 (Grid.aux512.dphi.pull 2 0xe472)))
private theorem q29xRead18Ok : q29xRead18.Valid 6 Sample.dphi :=
  (((Grid.certified256.dphi.short 2 0xa452 (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=114) (m:=1) (by decide +kernel))).append ((Grid.certified0.dphi.slice (i:=122) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.short 2 0xe472 (by decide +kernel))))
private def q29xRead19 : Source := (Grid.aux0.sinc.pull 6 0x150a80c2a0c024)
private theorem q29xRead19Ok : q29xRead19.Valid 6 Sample.sinc :=
  (Grid.certified0.sinc.short 6 0x150a80c2a0c024 (by decide +kernel))
private def q29xRead20 : Source := (((Grid.aux256.sinc.pull 2 0xa452).append 2 (Grid.aux512.sinc.slice 114 1)).append 3 ((Grid.aux0.sinc.slice 122 1).append 1 (Grid.aux512.sinc.pull 2 0xe472)))
private theorem q29xRead20Ok : q29xRead20.Valid 6 Sample.sinc :=
  (((Grid.certified256.sinc.short 2 0xa452 (by decide +kernel)).append (Grid.certified512.sinc.slice (i:=114) (m:=1) (by decide +kernel))).append ((Grid.certified0.sinc.slice (i:=122) (m:=1) (by decide +kernel)).append (Grid.certified512.sinc.short 2 0xe472 (by decide +kernel))))
private def q29xRead21 : Source := (Grid.aux0.th.pull 6 0x150a80c2a0c024)
private theorem q29xRead21Ok : q29xRead21.Valid 6 Sample.th :=
  (Grid.certified0.th.short 6 0x150a80c2a0c024 (by decide +kernel))
private def q29xRead22 : Source := (((Grid.aux256.th.pull 2 0xa452).append 2 (Grid.aux512.th.slice 114 1)).append 3 ((Grid.aux0.th.slice 122 1).append 1 (Grid.aux512.th.pull 2 0xe472)))
private theorem q29xRead22Ok : q29xRead22.Valid 6 Sample.th :=
  (((Grid.certified256.th.short 2 0xa452 (by decide +kernel)).append (Grid.certified512.th.slice (i:=114) (m:=1) (by decide +kernel))).append ((Grid.certified0.th.slice (i:=122) (m:=1) (by decide +kernel)).append (Grid.certified512.th.short 2 0xe472 (by decide +kernel))))
private def q29xRead23 : Source := (((Grid.page18944.discount.append 512 Grid.page20480.discount).append 1024 (Grid.page20992.discount.append 512 Grid.page23040.discount)).append 2048 (Grid.page21504.discount.append 512 Grid.page22528.discount))
private theorem q29xRead23Ok : q29xRead23.Valid 3072 Sample.v := (((Grid.verified18944.1.append Grid.verified20480.1).append (Grid.verified20992.1.append Grid.verified23040.1)).append (Grid.verified21504.1.append Grid.verified22528.1))
private def q29xRead24 : Source := (q29xRead23.block 6 0xa8009800600048003000100)
private theorem q29xRead24Ok : q29xRead24.Valid 6 Sample.v := (q29xRead23Ok.block (m:=6) (code:=0xa8009800600048003000100) (by decide +kernel))
private def q29xRead25 : Source := (((Grid.aux0.phi.pull 2 0x18ca8).append 2 (Grid.aux256.phi.slice 104 1)).append 3 ((Grid.aux0.phi.slice 63 1).append 1 (Grid.aux256.phi.pull 2 0xd068)))
private theorem q29xRead25Ok : q29xRead25.Valid 6 Sample.phi :=
  (((Grid.certified0.phi.short 2 0x18ca8 (by decide +kernel)).append (Grid.certified256.phi.slice (i:=104) (m:=1) (by decide +kernel))).append ((Grid.certified0.phi.slice (i:=63) (m:=1) (by decide +kernel)).append (Grid.certified256.phi.short 2 0xd068 (by decide +kernel))))
private def q29xRead26 : Source := (((Grid.aux0.dphi.pull 2 0x18ca8).append 2 (Grid.aux256.dphi.slice 104 1)).append 3 ((Grid.aux0.dphi.slice 63 1).append 1 (Grid.aux256.dphi.pull 2 0xd068)))
private theorem q29xRead26Ok : q29xRead26.Valid 6 Sample.dphi :=
  (((Grid.certified0.dphi.short 2 0x18ca8 (by decide +kernel)).append (Grid.certified256.dphi.slice (i:=104) (m:=1) (by decide +kernel))).append ((Grid.certified0.dphi.slice (i:=63) (m:=1) (by decide +kernel)).append (Grid.certified256.dphi.short 2 0xd068 (by decide +kernel))))
private def q29xRead27 : Source := (((Grid.aux0.dphi.pull 2 0x18ea9).append 2 (Grid.aux256.dphi.slice 105 1)).append 3 ((Grid.aux0.dphi.slice 64 1).append 1 (Grid.aux256.dphi.pull 2 0xd269)))
private theorem q29xRead27Ok : q29xRead27.Valid 6 Sample.dphi :=
  (((Grid.certified0.dphi.short 2 0x18ea9 (by decide +kernel)).append (Grid.certified256.dphi.slice (i:=105) (m:=1) (by decide +kernel))).append ((Grid.certified0.dphi.slice (i:=64) (m:=1) (by decide +kernel)).append (Grid.certified256.dphi.short 2 0xd269 (by decide +kernel))))
private def q29xRead28 : Source := (((Grid.page18432.price.append 512 Grid.page19968.price).append 1024 (Grid.page20480.price.append 512 Grid.page21504.price)).append 2048 Grid.page22016.price)
private theorem q29xRead28Ok : q29xRead28.Valid 2560 Sample.U := (((Grid.verified18432.2.append Grid.verified19968.2).append (Grid.verified20480.2.append Grid.verified21504.2)).append Grid.verified22016.2)
private def q29xRead29 : Source := (q29xRead28.block 6 0x90006000600050002000000)
private theorem q29xRead29Ok : q29xRead29.Valid 6 Sample.U := (q29xRead28Ok.block (m:=6) (code:=0x90006000600050002000000) (by decide +kernel))
private def q29xRead30 : Source := (((Grid.page19968.price.append 512 Grid.page21504.price).append 1024 (Grid.page24576.price.append 512 Grid.page22016.price)).append 2048 Grid.page23040.price)
private theorem q29xRead30Ok : q29xRead30.Valid 2560 Sample.U := (((Grid.verified19968.2.append Grid.verified21504.2).append (Grid.verified24576.2.append Grid.verified22016.2)).append Grid.verified23040.2)
private def q29xRead31 : Source := (q29xRead30.block 6 0x80107010401020102010001)
private theorem q29xRead31Ok : q29xRead31.Valid 6 Sample.U := (q29xRead30Ok.block (m:=6) (code:=0x80107010401020102010001) (by decide +kernel))
private def q29xRead32 : Source := (((Grid.page18944.price.append 512 Grid.page20480.price).append 1024 (Grid.page20992.price.append 512 Grid.page23040.price)).append 2048 (Grid.page21504.price.append 512 Grid.page22528.price))
private theorem q29xRead32Ok : q29xRead32.Valid 3072 Sample.U := (((Grid.verified18944.2.append Grid.verified20480.2).append (Grid.verified20992.2.append Grid.verified23040.2)).append (Grid.verified21504.2.append Grid.verified22528.2))
private def q29xRead33 : Source := (q29xRead32.block 6 0xa8009800600048003000100)
private theorem q29xRead33Ok : q29xRead33.Valid 6 Sample.U := (q29xRead32Ok.block (m:=6) (code:=0xa8009800600048003000100) (by decide +kernel))
private def q29xRead34 : Source := (q29xRead32.block 6 0xa8109810601048103010101)
private theorem q29xRead34Ok : q29xRead34.Valid 6 Sample.U := (q29xRead32Ok.block (m:=6) (code:=0xa8109810601048103010101) (by decide +kernel))
private def q29xRead35 : Source := (Grid.page0.discount.pull 6 0x28f43474f9d0e2)
private theorem q29xRead35Ok : q29xRead35.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x28f43474f9d0e2)
private def q29xRead36 : Source := (Grid.page0.discount.pull 6 0x341a0d0683427)
private theorem q29xRead36Ok : q29xRead36.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x341a0d0683427)
private def q29xRead37 : Source := (((Grid.aux0.psi.pull 2 0x18ca8).append 2 (Grid.aux256.psi.slice 104 1)).append 3 ((Grid.aux0.psi.slice 63 1).append 1 (Grid.aux256.psi.pull 2 0xd068)))
private theorem q29xRead37Ok : q29xRead37.Valid 6 Sample.psi :=
  (((Grid.certified0.psi.short 2 0x18ca8 (by decide +kernel)).append (Grid.certified256.psi.slice (i:=104) (m:=1) (by decide +kernel))).append ((Grid.certified0.psi.slice (i:=63) (m:=1) (by decide +kernel)).append (Grid.certified256.psi.short 2 0xd068 (by decide +kernel))))
private def q29xRead38 : Source := (((Grid.aux0.psi.pull 2 0x18ea9).append 2 (Grid.aux256.psi.slice 105 1)).append 3 ((Grid.aux0.psi.slice 64 1).append 1 (Grid.aux256.psi.pull 2 0xd269)))
private theorem q29xRead38Ok : q29xRead38.Valid 6 Sample.psi :=
  (((Grid.certified0.psi.short 2 0x18ea9 (by decide +kernel)).append (Grid.certified256.psi.slice (i:=105) (m:=1) (by decide +kernel))).append ((Grid.certified0.psi.slice (i:=64) (m:=1) (by decide +kernel)).append (Grid.certified256.psi.short 2 0xd269 (by decide +kernel))))
private def q29xRead39 : Source := (Grid.aux0.psi.pull 6 0x150a80c2a0c024)
private theorem q29xRead39Ok : q29xRead39.Valid 6 Sample.psi :=
  (Grid.certified0.psi.short 6 0x150a80c2a0c024 (by decide +kernel))
private def q29xRead40 : Source := (((Grid.aux256.psi.pull 2 0xa452).append 2 (Grid.aux512.psi.slice 114 1)).append 3 ((Grid.aux0.psi.slice 122 1).append 1 (Grid.aux512.psi.pull 2 0xe472)))
private theorem q29xRead40Ok : q29xRead40.Valid 6 Sample.psi :=
  (((Grid.certified256.psi.short 2 0xa452 (by decide +kernel)).append (Grid.certified512.psi.slice (i:=114) (m:=1) (by decide +kernel))).append ((Grid.certified0.psi.slice (i:=122) (m:=1) (by decide +kernel)).append (Grid.certified512.psi.short 2 0xe472 (by decide +kernel))))
private def q29xRead41 : Source := (Grid.page0.discount.pull 6 0x150a80c2a0c024)
private theorem q29xRead41Ok : q29xRead41.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x150a80c2a0c024)
private def q29xRead42 : Source := (((Grid.page0.discount.pull 2 0x2a351).append 2 (Grid.page512.discount.slice 113 1)).append 3 ((Grid.page0.discount.slice 121 1).append 1 (Grid.page512.discount.pull 2 0xe271)))
private theorem q29xRead42Ok : q29xRead42.Valid 6 Sample.v :=
  (((Grid.verified0.1.pullFull 2 0x2a351).append (Grid.verified512.1.slice (i:=113) (m:=1) (by decide +kernel))).append ((Grid.verified0.1.slice (i:=121) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 2 0xe271)))
private def q29xRead43 : Source := (Grid.page0.discount.pull 6 0x1d6ea2d3a54080)
private theorem q29xRead43Ok : q29xRead43.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x1d6ea2d3a54080)
private def q29xRead44 : Source := (((Grid.page512.discount.pull 3 0x6e0843d).append 3 (Grid.page0.discount.slice 273 1)).append 4 (Grid.page512.discount.pull 2 0x385bd))
private theorem q29xRead44Ok : q29xRead44.Valid 6 Sample.v :=
  (((Grid.verified512.1.pullFull 3 0x6e0843d).append (Grid.verified0.1.slice (i:=273) (m:=1) (by decide +kernel))).append (Grid.verified512.1.pullFull 2 0x385bd))
def q29xInput : Cubes := ⟨⟨⟨packedWord(6,40,288235323954036736,0xf000000000c000000000c000000000900000000060000000000000000000),true⟩,⟨packedWord(6,41,288235736270897152,0x180000000009000000000900000000018000000000c0000000000000000000),true⟩⟩,⟨⟨packedWord(6,32,288230382748781510,0xc49ba5e4),true⟩,⟨packedWord(6,0,288230389345851278,0x0),true⟩⟩,⟨⟨packedWord(6,43,288231475663339520,0x2edf00000005dbe00000000000000000176f8000000176f800000000000000000),true⟩,⟨packedWord(6,44,288233086141857792,0xa40c8000000a40c800000000000000000a40c8000000464e8000000464e8000000),true⟩⟩,⟨⟨packedWord(6,0,288231475663339520,0x0),true⟩,⟨packedWord(6,0,288256764430778368,0x0),true⟩⟩⟩
def q29xLeaf : LeafData := ⟨⟨⟨q29xRead2,q29xRead4⟩,⟨⟨packedWord(6,31,288230379372937216,0x60000000),true⟩,⟨q29xRead5,q29xRead6⟩⟩,⟨⟨packedWord(6,33,288232802002927616,0x22000000100000000800000003800000016000000000000000),true⟩,⟨q29xRead7,q29xRead8⟩⟩,⟨packedWord(6,0,288322002120688299,0x0),packedWord(6,46,288352544110353325,0xde38e38f58b378e38e3d62cde38e38f58b378e38e3d62cde38e38f58b000000000000)⟩,⟨q29xRead10,q29xRead12⟩,⟨⟨q29xRead13,⟨q29xRead14,q29xRead15⟩⟩,⟨q29xRead16,⟨q29xRead17,q29xRead18⟩⟩⟩,⟨q29xRead19,q29xRead20⟩,⟨q29xRead21,q29xRead22⟩,⟨⟨packedWord(6,26,288231475670176750,0x2127e04f06f9800000018d4e1e5efe8637b8464),packedWord(6,27,288231475691576405,0xc40b94076950878530a5691f68fda73c5)⟩,⟨packedWord(6,39,288275743789891919,0x20e75b2d1036bc64b7ae7c763384e8a59da14830fdcadb0cf0000000000),packedWord(6,45,288291127931006815,0x37c8d994e5a7bd3f0cca7fbdffa055842cef004ce8b2af7840663241200000000000)⟩,⟨packedWord(6,39,288230462606438522,0xa77905e3560000000000898e66a3b9131ccd477),packedWord(6,40,288230536456389874,0xdaad18bb0e00000000001bd3492dd5daad18bb0e)⟩,⟨packedWord(6,31,288231470783987504,0x2f6234be5f26237cbdc3efad7ed154f7016387a80000000),true⟩,⟨packedWord(6,41,288231596737057739,0x2d2a1cc987d6950e64c3e00000000005a5439930f97bc26060c2bde39347cd),true⟩⟩⟩,⟨⟨q29xRead24,(some ⟨⟨q29xRead25,⟨q29xRead26,q29xRead27⟩⟩,⟨q29xRead14,q29xRead18⟩,⟨⟨q29xRead13,⟨q29xRead14,q29xRead15⟩⟩,⟨q29xRead16,⟨q29xRead17,q29xRead18⟩⟩⟩⟩)⟩,⟨⟨q29xRead29,q29xRead31⟩,⟨q29xRead33,q29xRead34⟩,q29xRead35,q29xRead36,⟨packedWord(6,33,288231478395528693,0x94ba68da7b7fb0f5000000002db7515656dba8ab3555f4527),packedWord(6,33,288231480467495142,0x3b5d94bb1daeca5da0c77846db3bf2abdc1de2e76)⟩,⟨packedWord(6,38,288233107256539875,0xe3d08add430157922ddc055e48b7660ad2d51e6af0746210000000000),packedWord(6,38,288233107257896652,0xe3d09a5ce30157c62b4c055f18ad260ad5623b6af07b7e2c000000000)⟩,⟨packedWord(6,38,288233222081744253,0x9810238361e38058163cb286054cd5595bf69955656fda64000000000),packedWord(6,38,288233222083217517,0x98102e2085e38079a43cb286ea4f15595d6f68556575bda0000000000)⟩⟩,⟨⟨packedWord(6,39,288230462606438522,0xa77905e3560000000000898e66a3b9131ccd477),packedWord(6,40,288230536456389874,0xdaad18bb0e00000000001bd3492dd5daad18bb0e),packedWord(6,39,288230488480537907,0xf33e45967e0000000000aa70d620da6fede9593),packedWord(6,39,288230488480537908,0xf33e45967e0000000000aa70d620da6fede9593)⟩,⟨packedWord(6,37,288231330081052706,0xd455d114f8000000001cdb126d2ce6d893696),packedWord(6,36,288231432203309842,0x8978c81cd000000000438e3aa1b7d5db5084),packedWord(6,37,288231386644046862,0x865ee4c1200000000011bf5370a4a9525540a),packedWord(6,37,288231386644046863,0x865ee4c1200000000011bf5370a4a9525540a)⟩,⟨packedWord(6,36,288231406956119580,0x97c28ac2582ed83d9782ed83d976a16426294c889b1c8000000000),packedWord(6,35,288231427500460265,0x2e54e37e0cb39ef48ceeca8e97ed993a1ee5b32743dc800000000),packedWord(6,35,288231418087933237,0x3bb303f2de455d84ceff7485d413652f9e8604f1173d800000000),packedWord(6,35,288231418087933238,0x3bb303f2de455d84ceff7485d413652f9e8604f1173d800000000)⟩,⟨packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩,⟨packedWord(6,36,288231393747026157,0x5a6caf4a130e8e51c1fcdcb5f300000000006555f1fc00f29996b3),packedWord(6,36,288231437464430725,0x2b6cd74ec179fe47a2842c95c3a0000000003b8cafee46f44014e3),packedWord(6,36,288231416949042798,0x41d87734f23b9ac912c14ba11c3000000000537e47cef4bacc65dd),packedWord(6,36,288231416949042799,0x41d87734f23b9ac912c14ba11c3000000000537e47cef4bacc65dd)⟩⟩,⟨packedWord(6,38,288233107256539875,0xe3d08add430157922ddc055e48b7660ad2d51e6af0746210000000000),packedWord(6,38,288233222083217517,0x98102e2085e38079a43cb286ea4f15595d6f68556575bda0000000000),packedWord(6,38,288233167718059426,0xbb9c85d726694ff35e6cab1a52029d2374215d5fdc546b68000000000),packedWord(6,38,288233167718059427,0xbb9c85d726694ff35e6cab1a52029d2374215d5fdc546b68000000000)⟩,⟨packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩,⟨⟨packedWord(6,0,288322002120688299,0x0),packedWord(6,46,288352544110353325,0xde38e38f58b378e38e3d62cde38e38f58b378e38e3d62cde38e38f58b000000000000),packedWord(6,44,288335091544830075,0xfdf7df7eb31fdf7df7eb31fdf7df7eb31fdf7df7eb31fdf7df7eb3100000000000),packedWord(6,44,288335091544830076,0xfdf7df7eb31fdf7df7eb31fdf7df7eb31fdf7df7eb31fdf7df7eb3100000000000)⟩,⟨packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩,packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩⟩,(some ⟨⟨⟨q29xRead37,q29xRead38⟩,⟨q29xRead14,q29xRead18⟩,⟨⟨q29xRead13,⟨q29xRead14,q29xRead15⟩⟩,⟨q29xRead16,⟨q29xRead17,q29xRead18⟩⟩⟩,⟨q29xRead39,q29xRead40⟩,⟨packedWord(6,36,288231393896508889,0xf454ab4e10000000008a5a6c4598a5a6c459),packedWord(6,35,288231453194252307,0x8edb404300000000011cde8cd8c14cb1a58)⟩⟩,⟨packedWord(6,38,288233082460163487,0xeb4a7b5f3716c5cf105beeeb75d366ce442ffb6fab11739c000000000),packedWord(6,38,288233244970854928,0x84d554fa2597c67af2be1a5ab2e7d0b2ca5d1e4ef3df5704000000000),packedWord(6,38,288233161346978229,0xba0d9491165ef8be3fccf68d308a1c364e0fae60358080b0000000000),packedWord(6,38,288233161346978230,0xba0d9491165ef8be3fccf68d308a1c364e0fae60358080b0000000000)⟩⟩)⟩
theorem q29xLeafValid : q29xLeaf.Valid 6 := ⟨⟨⟨q29xRead2Ok,q29xRead4Ok⟩,⟨q29xRead5Ok,q29xRead6Ok⟩,⟨q29xRead7Ok,q29xRead8Ok⟩,⟨q29xRead10Ok,q29xRead12Ok⟩,⟨⟨q29xRead13Ok,⟨q29xRead14Ok,q29xRead15Ok⟩⟩,⟨q29xRead16Ok,⟨q29xRead17Ok,q29xRead18Ok⟩⟩⟩,⟨q29xRead19Ok,q29xRead20Ok⟩,⟨q29xRead21Ok,q29xRead22Ok⟩⟩,⟨⟨q29xRead24Ok,(by intro t ht; cases ht; exact ⟨⟨q29xRead25Ok,⟨q29xRead26Ok,q29xRead27Ok⟩⟩,⟨q29xRead14Ok,q29xRead18Ok⟩,⟨⟨q29xRead13Ok,⟨q29xRead14Ok,q29xRead15Ok⟩⟩,⟨q29xRead16Ok,⟨q29xRead17Ok,q29xRead18Ok⟩⟩⟩⟩)⟩,⟨⟨q29xRead29Ok,q29xRead31Ok⟩,⟨q29xRead33Ok,q29xRead34Ok⟩,q29xRead35Ok,q29xRead36Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q29xRead37Ok,q29xRead38Ok⟩,⟨q29xRead14Ok,q29xRead18Ok⟩,⟨⟨q29xRead13Ok,⟨q29xRead14Ok,q29xRead15Ok⟩⟩,⟨q29xRead16Ok,⟨q29xRead17Ok,q29xRead18Ok⟩⟩⟩,⟨q29xRead39Ok,q29xRead40Ok⟩⟩)⟩
def q29xPay : BasicRead := ⟨⟨q29xRead41,q29xRead42⟩,⟨q29xRead43,q29xRead44⟩,(.right ⟨packedWord(6,45,288247222939166725,0x26bfe6e70cfae47cc4b35255f36a78414fa7d276f7ddccb44815255de00000000000),packedWord(6,46,288256559353192979,0x4d0821b665c4cf717b79bfda2f0c4de0ef879ec0c8ba24227e4a19543000000000000)⟩ ⟨⟨packedWord(6,38,288233107256539875,0xe3d08add430157922ddc055e48b7660ad2d51e6af0746210000000000),packedWord(6,38,288233222083217517,0x98102e2085e38079a43cb286ea4f15595d6f68556575bda0000000000)⟩,⟨packedWord(6,36,288230399727764321,0xccba3bc00484848a92d7652c300000000029a52ab5b29c8878f1),packedWord(6,39,288230441094112702,0x2ca45948000000000c8b26f4bb400189af8607e25cda8b4c0e00d454)⟩⟩),⟨packedWord(6,45,288238144445941601,0xd9fb423500e000000000000b2ec1f304e659760f98273),packedWord(6,45,288238144445941602,0xd9fb423500e000000000000b2ec1f304e659760f98273)⟩,⟨packedWord(6,48,288329351028009760,0x8bd982f37ce3648c93b4bf61648c93b4bf6143f7c4ee5d7728f4ff2c5b5a000000000000),packedWord(6,48,288329351028009761,0x8bd982f37ce3648c93b4bf61648c93b4bf6143f7c4ee5d7728f4ff2c5b5a000000000000)⟩⟩
theorem q29xPayValid : q29xPay.Valid 6 := ⟨⟨q29xRead41Ok,q29xRead42Ok⟩,⟨q29xRead43Ok,q29xRead44Ok⟩⟩
theorem q29xCheck : Mixed.LeafData.basic q29xLeaf 6 pMiddleOne .post q29xInput q29xPay = true := by decide +kernel
theorem q29xDone  : Solved pMiddleOne .post 1 6 q29xInput := Mixed.basic q29xLeafValid q29xPayValid q29xCheck
end FreeOrder.FullInfo.Packed.GenOnePost
