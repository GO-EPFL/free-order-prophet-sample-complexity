import FreeOrder.FullInfo.FastPayment
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page13
import FreeOrder.FullInfo.PriceGrid.Page14
import FreeOrder.FullInfo.PriceGrid.Page15
import FreeOrder.FullInfo.MidSevenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSevenPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q100xRead1 : Source := (((Grid.page15360.discount.append 512 Grid.page15872.discount).append 1024 (Grid.page16896.discount.append 512 Grid.page17408.discount)).append 2048 ((Grid.page19968.discount.append 512 Grid.page21504.discount).append 1024 Grid.page24576.discount))
private theorem q100xRead1Ok : q100xRead1.Valid 3584 Sample.v := (((Grid.verified15360.1.append Grid.verified15872.1).append (Grid.verified16896.1.append Grid.verified17408.1)).append ((Grid.verified19968.1.append Grid.verified21504.1).append Grid.verified24576.1))
private def q100xRead2 : Source := (q100xRead1.block 8 0xc000a00080007000400040003000000)
private theorem q100xRead2Ok : q100xRead2.Valid 8 Sample.v := (q100xRead1Ok.block (m:=8) (code:=0xc000a00080007000400040003000000) (by decide +kernel))
private def q100xRead3 : Source := (((Grid.page16896.discount.append 512 Grid.page18432.discount).append 1024 (Grid.page17408.discount.append 512 Grid.page21504.discount)).append 2048 (Grid.page24576.discount.append 512 Grid.page30720.discount))
private theorem q100xRead3Ok : q100xRead3.Valid 3072 Sample.v := (((Grid.verified16896.1.append Grid.verified18432.1).append (Grid.verified17408.1.append Grid.verified21504.1)).append (Grid.verified24576.1.append Grid.verified30720.1))
private def q100xRead4 : Source := (q100xRead3.block 8 0xa000800060002000500020000000000)
private theorem q100xRead4Ok : q100xRead4.Valid 8 Sample.v := (q100xRead3Ok.block (m:=8) (code:=0xa000800060002000500020000000000) (by decide +kernel))
private def q100xRead5 : Source := (Grid.page0.discount.pull 8 0x49249249248a452291)
private theorem q100xRead5Ok : q100xRead5.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x49249249248a452291)
private def q100xRead6 : Source := (Grid.page0.discount.pull 8 0x49a4d2693492492492)
private theorem q100xRead6Ok : q100xRead6.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x49a4d2693492492492)
private def q100xRead7 : Source := (Grid.page4608.discount.pull 8 0xdc6df6fb4d96cb5fab)
private theorem q100xRead7Ok : q100xRead7.Valid 8 Sample.v :=
  (Grid.verified4608.1.pullFull 8 0xdc6df6fb4d96cb5fab)
private def q100xRead8 : Source := (Grid.page4608.discount.pull 8 0xdcee371b5d9ecf61ac)
private theorem q100xRead8Ok : q100xRead8.Valid 8 Sample.v :=
  (Grid.verified4608.1.pullFull 8 0xdcee371b5d9ecf61ac)
private def q100xRead9 : Source := (((Grid.page14336.discount.append 512 Grid.page15872.discount).append 1024 (Grid.page15360.discount.append 512 Grid.page18432.discount)).append 2048 (Grid.page20480.discount.append 512 Grid.page23552.discount))
private theorem q100xRead9Ok : q100xRead9.Valid 3072 Sample.v := (((Grid.verified14336.1.append Grid.verified15872.1).append (Grid.verified15360.1.append Grid.verified18432.1)).append (Grid.verified20480.1.append Grid.verified23552.1))
private def q100xRead10 : Source := (q100xRead9.block 8 0xaa508a506a703a704a702a501a700a5)
private theorem q100xRead10Ok : q100xRead10.Valid 8 Sample.v := (q100xRead9Ok.block (m:=8) (code:=0xaa508a506a703a704a702a501a700a5) (by decide +kernel))
private def q100xRead11 : Source := (((Grid.page16384.discount.append 512 Grid.page15872.discount).append 1024 (Grid.page17920.discount.append 512 Grid.page16896.discount)).append 2048 ((Grid.page17408.discount.append 512 Grid.page20480.discount).append 1024 (Grid.page24064.discount.append 512 Grid.page30208.discount)))
private theorem q100xRead11Ok : q100xRead11.Valid 4096 Sample.v := (((Grid.verified16384.1.append Grid.verified15872.1).append (Grid.verified17920.1.append Grid.verified16896.1)).append ((Grid.verified17408.1.append Grid.verified20480.1).append (Grid.verified24064.1.append Grid.verified30208.1)))
private def q100xRead12 : Source := (q100xRead11.block 8 0xe160c160b4709470647041603470016)
private theorem q100xRead12Ok : q100xRead12.Valid 8 Sample.v := (q100xRead11Ok.block (m:=8) (code:=0xe160c160b4709470647041603470016) (by decide +kernel))
private def q100xRead13 : Source := (Grid.aux256.phi.append 256 Grid.aux512.phi)
private theorem q100xRead13Ok : q100xRead13.Valid 512 Sample.phi := (Grid.certified256.phi.append Grid.certified512.phi)
private def q100xRead14 : Source := (q100xRead13.block 8 0xe900e901b801b801b800e901b800e9)
private theorem q100xRead14Ok : q100xRead14.Valid 8 Sample.phi := (q100xRead13Ok.block (m:=8) (code:=0xe900e901b801b801b800e901b800e9) (by decide +kernel))
private def q100xRead15 : Source := (Grid.aux256.dphi.append 256 Grid.aux512.dphi)
private theorem q100xRead15Ok : q100xRead15.Valid 512 Sample.dphi := (Grid.certified256.dphi.append Grid.certified512.dphi)
private def q100xRead16 : Source := (q100xRead15.block 8 0xe900e901b801b801b800e901b800e9)
private theorem q100xRead16Ok : q100xRead16.Valid 8 Sample.dphi := (q100xRead15Ok.block (m:=8) (code:=0xe900e901b801b801b800e901b800e9) (by decide +kernel))
private def q100xRead17 : Source := (q100xRead15.block 8 0xea00ea01b901b901b900ea01b900ea)
private theorem q100xRead17Ok : q100xRead17.Valid 8 Sample.dphi := (q100xRead15Ok.block (m:=8) (code:=0xea00ea01b901b901b900ea01b900ea) (by decide +kernel))
private def q100xRead18 : Source := (Grid.aux768.phi.append 256 Grid.aux1280.phi)
private theorem q100xRead18Ok : q100xRead18.Valid 512 Sample.phi := (Grid.certified768.phi.append Grid.certified1280.phi)
private def q100xRead19 : Source := (q100xRead18.block 8 0x5a005a015801580158005a0158005a)
private theorem q100xRead19Ok : q100xRead19.Valid 8 Sample.phi := (q100xRead18Ok.block (m:=8) (code:=0x5a005a015801580158005a0158005a) (by decide +kernel))
private def q100xRead20 : Source := (Grid.aux768.dphi.append 256 Grid.aux1280.dphi)
private theorem q100xRead20Ok : q100xRead20.Valid 512 Sample.dphi := (Grid.certified768.dphi.append Grid.certified1280.dphi)
private def q100xRead21 : Source := (q100xRead20.block 8 0x5a005a015801580158005a0158005a)
private theorem q100xRead21Ok : q100xRead21.Valid 8 Sample.dphi := (q100xRead20Ok.block (m:=8) (code:=0x5a005a015801580158005a0158005a) (by decide +kernel))
private def q100xRead22 : Source := (q100xRead20.block 8 0x5b005b015901590159005b0159005b)
private theorem q100xRead22Ok : q100xRead22.Valid 8 Sample.dphi := (q100xRead20Ok.block (m:=8) (code:=0x5b005b015901590159005b0159005b) (by decide +kernel))
private def q100xRead23 : Source := (Grid.aux256.sinc.append 256 Grid.aux512.sinc)
private theorem q100xRead23Ok : q100xRead23.Valid 512 Sample.sinc := (Grid.certified256.sinc.append Grid.certified512.sinc)
private def q100xRead24 : Source := (q100xRead23.block 8 0xe900e901b801b801b800e901b800e9)
private theorem q100xRead24Ok : q100xRead24.Valid 8 Sample.sinc := (q100xRead23Ok.block (m:=8) (code:=0xe900e901b801b801b800e901b800e9) (by decide +kernel))
private def q100xRead25 : Source := (Grid.aux768.sinc.append 256 Grid.aux1280.sinc)
private theorem q100xRead25Ok : q100xRead25.Valid 512 Sample.sinc := (Grid.certified768.sinc.append Grid.certified1280.sinc)
private def q100xRead26 : Source := (q100xRead25.block 8 0x5b005b015901590159005b0159005b)
private theorem q100xRead26Ok : q100xRead26.Valid 8 Sample.sinc := (q100xRead25Ok.block (m:=8) (code:=0x5b005b015901590159005b0159005b) (by decide +kernel))
private def q100xRead27 : Source := (Grid.aux256.th.append 256 Grid.aux512.th)
private theorem q100xRead27Ok : q100xRead27.Valid 512 Sample.th := (Grid.certified256.th.append Grid.certified512.th)
private def q100xRead28 : Source := (q100xRead27.block 8 0xe900e901b801b801b800e901b800e9)
private theorem q100xRead28Ok : q100xRead28.Valid 8 Sample.th := (q100xRead27Ok.block (m:=8) (code:=0xe900e901b801b801b800e901b800e9) (by decide +kernel))
private def q100xRead29 : Source := (Grid.aux768.th.append 256 Grid.aux1280.th)
private theorem q100xRead29Ok : q100xRead29.Valid 512 Sample.th := (Grid.certified768.th.append Grid.certified1280.th)
private def q100xRead30 : Source := (q100xRead29.block 8 0x5b005b015901590159005b0159005b)
private theorem q100xRead30Ok : q100xRead30.Valid 8 Sample.th := (q100xRead29Ok.block (m:=8) (code:=0x5b005b015901590159005b0159005b) (by decide +kernel))
private def q100xRead31 : Source := (((Grid.page15872.discount.append 512 Grid.page16384.discount).append 1024 (Grid.page17408.discount.append 512 Grid.page16896.discount)).append 2048 ((Grid.page17920.discount.append 512 Grid.page20480.discount).append 1024 (Grid.page23040.discount.append 512 Grid.page27648.discount)))
private theorem q100xRead31Ok : q100xRead31.Valid 4096 Sample.v := (((Grid.verified15872.1.append Grid.verified16384.1).append (Grid.verified17408.1.append Grid.verified16896.1)).append ((Grid.verified17920.1.append Grid.verified20480.1).append (Grid.verified23040.1.append Grid.verified27648.1)))
private def q100xRead32 : Source := (q100xRead31.block 8 0xe000c000b0008800780050002800100)
private theorem q100xRead32Ok : q100xRead32.Valid 8 Sample.v := (q100xRead31Ok.block (m:=8) (code:=0xe000c000b0008800780050002800100) (by decide +kernel))
private def q100xRead33 : Source := (((Grid.page15360.price.append 512 Grid.page15872.price).append 1024 (Grid.page16896.price.append 512 Grid.page17408.price)).append 2048 ((Grid.page19968.price.append 512 Grid.page21504.price).append 1024 Grid.page24576.price))
private theorem q100xRead33Ok : q100xRead33.Valid 3584 Sample.U := (((Grid.verified15360.2.append Grid.verified15872.2).append (Grid.verified16896.2.append Grid.verified17408.2)).append ((Grid.verified19968.2.append Grid.verified21504.2).append Grid.verified24576.2))
private def q100xRead34 : Source := (q100xRead33.block 8 0xc000a00080007000400040003000000)
private theorem q100xRead34Ok : q100xRead34.Valid 8 Sample.U := (q100xRead33Ok.block (m:=8) (code:=0xc000a00080007000400040003000000) (by decide +kernel))
private def q100xRead35 : Source := (((Grid.page16896.price.append 512 Grid.page18432.price).append 1024 (Grid.page17408.price.append 512 Grid.page21504.price)).append 2048 (Grid.page24576.price.append 512 Grid.page30720.price))
private theorem q100xRead35Ok : q100xRead35.Valid 3072 Sample.U := (((Grid.verified16896.2.append Grid.verified18432.2).append (Grid.verified17408.2.append Grid.verified21504.2)).append (Grid.verified24576.2.append Grid.verified30720.2))
private def q100xRead36 : Source := (q100xRead35.block 8 0xa010801060102010501020100010001)
private theorem q100xRead36Ok : q100xRead36.Valid 8 Sample.U := (q100xRead35Ok.block (m:=8) (code:=0xa010801060102010501020100010001) (by decide +kernel))
private def q100xRead37 : Source := (((Grid.page15872.price.append 512 Grid.page16384.price).append 1024 (Grid.page17408.price.append 512 Grid.page16896.price)).append 2048 ((Grid.page17920.price.append 512 Grid.page20480.price).append 1024 (Grid.page23040.price.append 512 Grid.page27648.price)))
private theorem q100xRead37Ok : q100xRead37.Valid 4096 Sample.U := (((Grid.verified15872.2.append Grid.verified16384.2).append (Grid.verified17408.2.append Grid.verified16896.2)).append ((Grid.verified17920.2.append Grid.verified20480.2).append (Grid.verified23040.2.append Grid.verified27648.2)))
private def q100xRead38 : Source := (q100xRead37.block 8 0xe000c000b0008800780050002800100)
private theorem q100xRead38Ok : q100xRead38.Valid 8 Sample.U := (q100xRead37Ok.block (m:=8) (code:=0xe000c000b0008800780050002800100) (by decide +kernel))
private def q100xRead39 : Source := (q100xRead37.block 8 0xe010c010b0108810781050102810101)
private theorem q100xRead39Ok : q100xRead39.Valid 8 Sample.U := (q100xRead37Ok.block (m:=8) (code:=0xe010c010b0108810781050102810101) (by decide +kernel))
private def q100xRead40 : Source := (Grid.page512.discount.append 512 Grid.page1024.discount)
private theorem q100xRead40Ok : q100xRead40.Valid 1024 Sample.v := (Grid.verified512.1.append Grid.verified1024.1)
private def q100xRead41 : Source := (q100xRead40.block 8 0x21a01f102ce026c024c017602290141)
private theorem q100xRead41Ok : q100xRead41.Valid 8 Sample.v := (q100xRead40Ok.block (m:=8) (code:=0x21a01f102ce026c024c017602290141) (by decide +kernel))
private def q100xRead42 : Source := (Grid.page0.discount.pull 8 0x99cca632f974b6592a)
private theorem q100xRead42Ok : q100xRead42.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x99cca632f974b6592a)
private def q100xRead43 : Source := (Grid.page0.discount.append 512 Grid.page512.discount)
private theorem q100xRead43Ok : q100xRead43.Valid 1024 Sample.v := (Grid.verified0.1.append Grid.verified512.1)
private def q100xRead44 : Source := (q100xRead43.block 8 0x1e901e902b802b802b801e902b801e9)
private theorem q100xRead44Ok : q100xRead44.Valid 8 Sample.v := (q100xRead43Ok.block (m:=8) (code:=0x1e901e902b802b802b801e902b801e9) (by decide +kernel))
private def q100xRead45 : Source := (q100xRead40.block 8 0x15a015a035803580358015a0358015a)
private theorem q100xRead45Ok : q100xRead45.Valid 8 Sample.v := (q100xRead40Ok.block (m:=8) (code:=0x15a015a035803580358015a0358015a) (by decide +kernel))
private def q100xRead46 : Source := (Grid.page1024.discount.pull 8 0x7f37f2966a9a267e60)
private theorem q100xRead46Ok : q100xRead46.Valid 8 Sample.v :=
  (Grid.verified1024.1.pullFull 8 0x7f37f2966a9a267e60)
private def q100xRead47 : Source := ((Grid.page1536.discount.append 512 Grid.page2048.discount).append 1024 Grid.page2560.discount)
private theorem q100xRead47Ok : q100xRead47.Valid 1536 Sample.v := ((Grid.verified1536.1.append Grid.verified2048.1).append Grid.verified2560.1)
private def q100xRead48 : Source := (q100xRead47.block 8 0x1b5018c0467040303e3011003bf00db)
private theorem q100xRead48Ok : q100xRead48.Valid 8 Sample.v := (q100xRead47Ok.block (m:=8) (code:=0x1b5018c0467040303e3011003bf00db) (by decide +kernel))
def q100xInput : Cubes := ⟨⟨⟨packedWord(8,42,288234499320315904,0x9000000000180000000004800000000090000000001800000000060000000000c0000000000000000000),true⟩,⟨packedWord(8,42,288234911637176320,0xd8000000001e0000000004800000000060000000000c0000000006000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(8,0,288230452018014060,0x0),true⟩,⟨packedWord(8,0,288230469610200105,0x0),true⟩⟩,⟨⟨packedWord(8,40,288232280902598656,0xbb7c000000bb7c000000bb7c0000000000000000bb7c0000000000000000),true⟩,⟨packedWord(8,41,288233086141857792,0x2edf000000176f8000000bb7c00000000000000002edf00000000000000000),true⟩⟩,⟨⟨packedWord(8,0,288231475663339520,0x0),true⟩,⟨packedWord(8,0,288256764430778368,0x0),true⟩⟩⟩
def q100xLeaf : LeafData := ⟨⟨⟨q100xRead2,q100xRead4⟩,⟨⟨packedWord(8,29,288230415074852864,0x8000000400000020000001000000000000000000000000000000000000),true⟩,⟨q100xRead5,q100xRead6⟩⟩,⟨⟨packedWord(8,32,288231727724232704,0xd0000000c0000000c00000009000000070000000700000004000000000000000),true⟩,⟨q100xRead7,q100xRead8⟩⟩,⟨packedWord(8,0,288243311582626750,0x0),packedWord(8,0,288246311102839047,0x0)⟩,⟨q100xRead10,q100xRead12⟩,⟨⟨q100xRead14,⟨q100xRead16,q100xRead17⟩⟩,⟨q100xRead19,⟨q100xRead21,q100xRead22⟩⟩⟩,⟨q100xRead24,q100xRead26⟩,⟨q100xRead28,q100xRead30⟩,⟨⟨packedWord(8,29,288231475663766696,0x1f19e08505505cb574666841c52028fe17a30156a555ba411f),packedWord(8,30,288231475673611183,0x221b8061b5bda09658c647833169d196e5091c00b492f68bacc6)⟩,⟨packedWord(8,38,288236772608939223,0x9b5225538a1a26e3ad16d2999339cf37b2608625ec328f54d67babccd0a69ee726c000000000),packedWord(8,38,288238332110356891,0x8a9eb393fde8e5f3d0d607106d244b222b7e2b1850eed1ecc4e654c9f00000000001ac1ab735)⟩,⟨packedWord(8,38,288230655965295302,0x9addb3bd7e6b76cef5f000000000000000000000000000026b76cef5f00000000026b76cef5f),packedWord(8,38,288230822251422246,0xafa35d1936be8d7464d00000000000000000000000000002be8d7464d0000000002be8d7464d)⟩,⟨packedWord(8,29,288231437057198864,0x41d18bc6996c50ac7b12d7e91cdb31121cb6e50fbb3a4f39ff),true⟩,⟨packedWord(8,39,288231596014758258,0x25308a8c82ca6115190594c22a320a00000000025308a8c828000000000),true⟩⟩⟩,⟨⟨q100xRead32,none⟩,⟨⟨q100xRead34,q100xRead36⟩,⟨q100xRead38,q100xRead39⟩,q100xRead41,q100xRead42,⟨packedWord(8,35,288231476271798721,0x1fa5630d09ab968c6abbf369556abafce90aefcda5560836a49d4106d493a),packedWord(8,35,288231478395529011,0x2db7519b8aaafa388ad7425ece723af8320e475f06423a270952d87871e6e)⟩,⟨packedWord(8,40,288232802267141169,0x9488fe4b9b771842098f61bee5ff36377765a90b266f2ba788266f2ba78813ed8dbfe80000000000),packedWord(8,40,288232802268211837,0x9489080448771849a70361beec23da37776906b6266f2df407266f2df40713ed8eec340000000000)⟩,⟨packedWord(8,40,288232967341071061,0x882b5b079b6e19d247db50a916294120939d2dc4110839f94920939d2dc400000000000000000000),packedWord(8,40,288232967342292384,0x882b6464376e19d9b40950a91b7a3520939f3ee311083b0a7420939f3ee300000000000000000000)⟩⟩,⟨⟨packedWord(8,38,288230655965295302,0x9addb3bd7e6b76cef5f000000000000000000000000000026b76cef5f00000000026b76cef5f),packedWord(8,38,288230822251422246,0xafa35d1936be8d7464d00000000000000000000000000002be8d7464d0000000002be8d7464d),packedWord(8,38,288230720062643369,0xa7aa7e2a029ea9f8a80000000000000000000000000000029ea9f8a8000000000029ea9f8a80),packedWord(8,38,288230720062643370,0xa7aa7e2a029ea9f8a80000000000000000000000000000029ea9f8a8000000000029ea9f8a80)⟩,⟨packedWord(8,37,288231200371662489,0x9e07cf3374f03e799b80000000000000000000000000004f03e799b80000000013c0f9e66e),packedWord(8,36,288231315852394930,0x9e02c96fc9e02c96fc0000000000000000000000000009e02c96fc0000000009e02c96fc),packedWord(8,36,288231258460629382,0xef59f2787ef59f2787000000000000000000000000000ef59f2787000000000ef59f2787),packedWord(8,36,288231258460629383,0xef59f2787ef59f2787000000000000000000000000000ef59f2787000000000ef59f2787)⟩,⟨packedWord(8,37,288231339700376591,0xdf3cfb136df5e65be928e295c7aac9b09538e4831612052418b090289b0e2fefe000000000),packedWord(8,37,288231378458645497,0xae48b635c4b85cca6bdda2da79526a295082a1ca6e96409a8a5420a8000000000000000000),packedWord(8,37,288231360511566610,0xc833121a3558dd7430e2e367a13c9594339dc305132a979f0a5f43e445630790a000000000),packedWord(8,37,288231360511566611,0xc833121a3558dd7430e2e367a13c9594339dc305132a979f0a5f43e445630790a000000000)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨packedWord(8,37,288231397421840229,0x854ccd19c3bcb08a2e1585469ef6569658ed9176db8fe7a1a2e8d840000000000430e9a877),packedWord(8,36,288231433538615861,0x99018b5d68b69d61ce68a07eb6b2fc3ce8ee19f8dd6cd4f96a97950000000002d5bd5a91),packedWord(8,36,288231416612002739,0xd1f18faf6bd372fd798abd00987423563cf023ebae5df6bf3c9a270000000003afb92e75),packedWord(8,36,288231416612002740,0xd1f18faf6bd372fd798abd00987423563cf023ebae5df6bf3c9a270000000003afb92e75)⟩⟩,⟨packedWord(8,40,288232802267141169,0x9488fe4b9b771842098f61bee5ff36377765a90b266f2ba788266f2ba78813ed8dbfe80000000000),packedWord(8,40,288232967342292384,0x882b6464376e19d9b40950a91b7a3520939f3ee311083b0a7420939f3ee300000000000000000000),packedWord(8,40,288232887857604734,0x91737e3ee273d564ed2e592010bffe2b7f01dfdf1b3557b31e2389d8fa2d096f6404130000000000),packedWord(8,40,288232887857604735,0x91737e3ee273d564ed2e592010bffe2b7f01dfdf1b3557b31e2389d8fa2d096f6404130000000000)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨⟨packedWord(8,0,288243311582626750,0x0),packedWord(8,0,288246311102839047,0x0),packedWord(8,0,288244655523501169,0x0),packedWord(8,0,288244655523501170,0x0)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q100xLeafValid : q100xLeaf.Valid 8 := ⟨⟨⟨q100xRead2Ok,q100xRead4Ok⟩,⟨q100xRead5Ok,q100xRead6Ok⟩,⟨q100xRead7Ok,q100xRead8Ok⟩,⟨q100xRead10Ok,q100xRead12Ok⟩,⟨⟨q100xRead14Ok,⟨q100xRead16Ok,q100xRead17Ok⟩⟩,⟨q100xRead19Ok,⟨q100xRead21Ok,q100xRead22Ok⟩⟩⟩,⟨q100xRead24Ok,q100xRead26Ok⟩,⟨q100xRead28Ok,q100xRead30Ok⟩⟩,⟨⟨q100xRead32Ok,(by intro t ht; cases ht)⟩,⟨⟨q100xRead34Ok,q100xRead36Ok⟩,⟨q100xRead38Ok,q100xRead39Ok⟩,q100xRead41Ok,q100xRead42Ok⟩⟩,(by intro t ht; cases ht)⟩
def q100xPay : BasicRead := ⟨⟨q100xRead44,q100xRead45⟩,⟨q100xRead46,q100xRead48⟩,(.right ⟨packedWord(8,46,288239498575439624,0x9ca9617e7fd52ed4ce5439c32a2e277afb05458f34b1920d6548481e182f3af72ef4e06d81d915fe800000000000),packedWord(8,48,288244153240760142,0xf5c2f7d71c1d3404b724368313e8187307d1046a09cde33a0207f8eeb4340508bcb18182000000000000007e9ef0d413)⟩ ⟨⟨packedWord(8,40,288232802267141169,0x9488fe4b9b771842098f61bee5ff36377765a90b266f2ba788266f2ba78813ed8dbfe80000000000),packedWord(8,40,288232967342292384,0x882b6464376e19d9b40950a91b7a3520939f3ee311083b0a7420939f3ee300000000000000000000)⟩,⟨packedWord(8,36,288230407990591151,0x740f59775662f2246e9e6316dc1a2c5a8587e42039a47a8adabd18efda6e78e),packedWord(8,39,288230546729207697,0xbe91ba1326aa9256d43831e1594f6800000000001af9b4e8661ccf939a40f4fa11b11bf010d42b)⟩⟩),⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩⟩
theorem q100xPayValid : q100xPay.Valid 8 := ⟨⟨q100xRead44Ok,q100xRead45Ok⟩,⟨q100xRead46Ok,q100xRead48Ok⟩⟩
theorem q100xCheck : Mixed.ExactPayment.basic q100xLeaf 8 pMidSeven .post q100xInput q100xPay = true := by decide +kernel
theorem q100xDone  : Solved pMidSeven .post 1 8 q100xInput := Mixed.ExactPayment.basic_sound q100xLeafValid q100xPayValid q100xCheck
end FreeOrder.FullInfo.Packed.GenSevenPost
