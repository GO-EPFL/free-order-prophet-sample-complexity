import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page31
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile64512
import FreeOrder.FullInfo.HighGrid.Tile67584
import FreeOrder.FullInfo.HighGrid.Tile73728
import FreeOrder.FullInfo.HighGrid.Tile79872
import FreeOrder.FullInfo.HighGrid.Tile84480
import FreeOrder.FullInfo.HighGrid.Tile86016
import FreeOrder.FullInfo.HighGrid.Tile92160
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.PriceGrid.Page13
import FreeOrder.FullInfo.PriceGrid.Page16
import FreeOrder.FullInfo.PriceGrid.Page20
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page26
import FreeOrder.FullInfo.PriceGrid.Page29
import FreeOrder.FullInfo.PriceGrid.Page32
import FreeOrder.FullInfo.PriceGrid.Page33
import FreeOrder.FullInfo.PriceGrid.Page34
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.PriceGrid.Page37
import FreeOrder.FullInfo.PriceGrid.Page39
import FreeOrder.FullInfo.PriceGrid.Page40
import FreeOrder.FullInfo.PriceGrid.Page42
import FreeOrder.FullInfo.PriceGrid.Page43
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.PriceGrid.Page46
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.MidFivePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFiveLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q664xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q664xRead1Ok : q664xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q664xRead2 : Source := (q664xRead1.block 9 0x80006000400020008000600040002000000)
private theorem q664xRead2Ok : q664xRead2.Valid 9 Sample.v := (q664xRead1Ok.block (m:=9) (code:=0x80006000400020008000600040002000000) (by decide +kernel))
private def q664xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q664xRead3Ok : q664xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q664xRead4 : Source := (q664xRead3.block 9 0x80006000400020008000600040002000000)
private theorem q664xRead4Ok : q664xRead4.Valid 9 Sample.v := (q664xRead3Ok.block (m:=9) (code:=0x80006000400020008000600040002000000) (by decide +kernel))
private def q664xRead5 : Source := (Grid.page0.discount.pull 9 0x572b95cae572b95cae57)
private theorem q664xRead5Ok : q664xRead5.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x572b95cae572b95cae57)
private def q664xRead6 : Source := (Grid.page0.discount.pull 9 0x582c160b0582c160b058)
private theorem q664xRead6Ok : q664xRead6.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x582c160b0582c160b058)
private def q664xRead7 : Source := (Grid.page5632.discount.pull 9 0x1349a4d269349a4d26934)
private theorem q664xRead7Ok : q664xRead7.Valid 9 Sample.v :=
  (Grid.verified5632.1.pullFull 9 0x1349a4d269349a4d26934)
private def q664xRead8 : Source := (Grid.page5632.discount.pull 9 0x1359acd66b359acd66b35)
private theorem q664xRead8Ok : q664xRead8.Valid 9 Sample.v :=
  (Grid.verified5632.1.pullFull 9 0x1359acd66b359acd66b35)
private def q664xRead9 : Source := (((Grid.page0.discount.pull 3 0x0).append 3 (Grid.page1024.discount.slice 293 1)).append 4 ((Grid.page7168.discount.slice 293 1).append 1 (Grid.page0.discount.pull 4 0x0)))
private theorem q664xRead9Ok : q664xRead9.Valid 9 Sample.v :=
  (((Grid.verified0.1.pullFull 3 0x0).append (Grid.verified1024.1.slice (i:=293) (m:=1) (by decide +kernel))).append ((Grid.verified7168.1.slice (i:=293) (m:=1) (by decide +kernel)).append (Grid.verified0.1.pullFull 4 0x0)))
private def q664xRead10 : Source := ((((Grid.page40960.discount.append 512 Grid.page47104.discount).append 1024 (Grid.page53248.discount.append 512 Grid.page59392.discount)).append 2048 ((Grid.page65536.discount.append 512 Grid.page14848.discount).append 1024 (Grid.page20992.discount.append 512 Grid.page27136.discount))).append 4096 Grid.page33280.discount)
private theorem q664xRead10Ok : q664xRead10.Valid 4608 Sample.v := ((((Grid.verified40960.1.append Grid.verified47104.1).append (Grid.verified53248.1.append Grid.verified59392.1)).append ((Grid.verified65536.1.append Grid.verified14848.1).append (Grid.verified20992.1.append Grid.verified27136.1))).append Grid.verified33280.1)
private def q664xRead11 : Source := (q664xRead10.block 9 0x11590f590d590b5909560756055603560156)
private theorem q664xRead11Ok : q664xRead11.Valid 9 Sample.v := (q664xRead10Ok.block (m:=9) (code:=0x11590f590d590b5909560756055603560156) (by decide +kernel))
private def q664xRead12 : Source := ((Grid.aux32256.phi.pull 5 0xa954aa552a9).append 5 (Grid.aux64512.phi.pull 4 0x532994ca6))
private theorem q664xRead12Ok : q664xRead12.Valid 9 Sample.phi :=
  ((Grid.certified32256.phi.short 5 0xa954aa552a9 (by decide +kernel)).append (Grid.certified64512.phi.short 4 0x532994ca6 (by decide +kernel)))
private def q664xRead13 : Source := ((Grid.aux32256.dphi.pull 5 0xa954aa552a9).append 5 (Grid.aux64512.dphi.pull 4 0x532994ca6))
private theorem q664xRead13Ok : q664xRead13.Valid 9 Sample.dphi :=
  ((Grid.certified32256.dphi.short 5 0xa954aa552a9 (by decide +kernel)).append (Grid.certified64512.dphi.short 4 0x532994ca6 (by decide +kernel)))
private def q664xRead14 : Source := ((Grid.aux32256.dphi.pull 5 0xaa552a954aa).append 5 (Grid.aux64512.dphi.pull 4 0x53a9d4ea7))
private theorem q664xRead14Ok : q664xRead14.Valid 9 Sample.dphi :=
  ((Grid.certified32256.dphi.short 5 0xaa552a954aa (by decide +kernel)).append (Grid.certified64512.dphi.short 4 0x53a9d4ea7 (by decide +kernel)))
private def q664xRead15 : Source := (((Grid.aux67584.phi.append 256 Grid.aux73728.phi).append 512 (Grid.aux79872.phi.append 256 Grid.aux84480.phi)).append 1024 (Grid.aux86016.phi.append 256 Grid.aux92160.phi))
private theorem q664xRead15Ok : q664xRead15.Valid 1536 Sample.phi := (((Grid.certified67584.phi.append Grid.certified73728.phi).append (Grid.certified79872.phi.append Grid.certified84480.phi)).append (Grid.certified86016.phi.append Grid.certified92160.phi))
private def q664xRead16 : Source := (q664xRead15.block 9 0x5cc04cc02cc01cc03da03da02cc01cc00cc)
private theorem q664xRead16Ok : q664xRead16.Valid 9 Sample.phi := (q664xRead15Ok.block (m:=9) (code:=0x5cc04cc02cc01cc03da03da02cc01cc00cc) (by decide +kernel))
private def q664xRead17 : Source := (((Grid.aux67584.dphi.append 256 Grid.aux73728.dphi).append 512 (Grid.aux79872.dphi.append 256 Grid.aux84480.dphi)).append 1024 (Grid.aux86016.dphi.append 256 Grid.aux92160.dphi))
private theorem q664xRead17Ok : q664xRead17.Valid 1536 Sample.dphi := (((Grid.certified67584.dphi.append Grid.certified73728.dphi).append (Grid.certified79872.dphi.append Grid.certified84480.dphi)).append (Grid.certified86016.dphi.append Grid.certified92160.dphi))
private def q664xRead18 : Source := (q664xRead17.block 9 0x5cc04cc02cc01cc03da03da02cc01cc00cc)
private theorem q664xRead18Ok : q664xRead18.Valid 9 Sample.dphi := (q664xRead17Ok.block (m:=9) (code:=0x5cc04cc02cc01cc03da03da02cc01cc00cc) (by decide +kernel))
private def q664xRead19 : Source := (q664xRead17.block 9 0x5cd04cd02cd01cd03db03db02cd01cd00cd)
private theorem q664xRead19Ok : q664xRead19.Valid 9 Sample.dphi := (q664xRead17Ok.block (m:=9) (code:=0x5cd04cd02cd01cd03db03db02cd01cd00cd) (by decide +kernel))
private def q664xRead20 : Source := ((Grid.aux32256.sinc.pull 5 0xa954aa552a9).append 5 (Grid.aux64512.sinc.pull 4 0x532994ca6))
private theorem q664xRead20Ok : q664xRead20.Valid 9 Sample.sinc :=
  ((Grid.certified32256.sinc.short 5 0xa954aa552a9 (by decide +kernel)).append (Grid.certified64512.sinc.short 4 0x532994ca6 (by decide +kernel)))
private def q664xRead21 : Source := (((Grid.aux67584.sinc.append 256 Grid.aux73728.sinc).append 512 (Grid.aux79872.sinc.append 256 Grid.aux84480.sinc)).append 1024 (Grid.aux86016.sinc.append 256 Grid.aux92160.sinc))
private theorem q664xRead21Ok : q664xRead21.Valid 1536 Sample.sinc := (((Grid.certified67584.sinc.append Grid.certified73728.sinc).append (Grid.certified79872.sinc.append Grid.certified84480.sinc)).append (Grid.certified86016.sinc.append Grid.certified92160.sinc))
private def q664xRead22 : Source := (q664xRead21.block 9 0x5cd04cd02cd01cd03db03db02cd01cd00cd)
private theorem q664xRead22Ok : q664xRead22.Valid 9 Sample.sinc := (q664xRead21Ok.block (m:=9) (code:=0x5cd04cd02cd01cd03db03db02cd01cd00cd) (by decide +kernel))
private def q664xRead23 : Source := ((Grid.aux32256.th.pull 5 0xa954aa552a9).append 5 (Grid.aux64512.th.pull 4 0x532994ca6))
private theorem q664xRead23Ok : q664xRead23.Valid 9 Sample.th :=
  ((Grid.certified32256.th.short 5 0xa954aa552a9 (by decide +kernel)).append (Grid.certified64512.th.short 4 0x532994ca6 (by decide +kernel)))
private def q664xRead24 : Source := (((Grid.aux67584.th.append 256 Grid.aux73728.th).append 512 (Grid.aux79872.th.append 256 Grid.aux84480.th)).append 1024 (Grid.aux86016.th.append 256 Grid.aux92160.th))
private theorem q664xRead24Ok : q664xRead24.Valid 1536 Sample.th := (((Grid.certified67584.th.append Grid.certified73728.th).append (Grid.certified79872.th.append Grid.certified84480.th)).append (Grid.certified86016.th.append Grid.certified92160.th))
private def q664xRead25 : Source := (q664xRead24.block 9 0x5cd04cd02cd01cd03db03db02cd01cd00cd)
private theorem q664xRead25Ok : q664xRead25.Valid 9 Sample.th := (q664xRead24Ok.block (m:=9) (code:=0x5cd04cd02cd01cd03db03db02cd01cd00cd) (by decide +kernel))
private def q664xRead26 : Source := (((Grid.page70656.discount.append 512 Grid.page76800.discount).append 1024 (Grid.page82944.discount.append 512 Grid.page89088.discount)).append 2048 Grid.page95232.discount)
private theorem q664xRead26Ok : q664xRead26.Valid 2560 Sample.v := (((Grid.verified70656.1.append Grid.verified76800.1).append (Grid.verified82944.1.append Grid.verified89088.1)).append Grid.verified95232.1)
private def q664xRead27 : Source := (q664xRead26.block 9 0x80006000400020008000600040002000000)
private theorem q664xRead27Ok : q664xRead27.Valid 9 Sample.v := (q664xRead26Ok.block (m:=9) (code:=0x80006000400020008000600040002000000) (by decide +kernel))
private def q664xRead28 : Source := (((Grid.page67584.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 Grid.page92160.price)
private theorem q664xRead28Ok : q664xRead28.Valid 2560 Sample.U := (((Grid.verified67584.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append Grid.verified92160.2)
private def q664xRead29 : Source := (q664xRead28.block 9 0x80006000400020008000600040002000000)
private theorem q664xRead29Ok : q664xRead29.Valid 9 Sample.U := (q664xRead28Ok.block (m:=9) (code:=0x80006000400020008000600040002000000) (by decide +kernel))
private def q664xRead30 : Source := (((Grid.page73728.price.append 512 Grid.page79872.price).append 1024 (Grid.page86016.price.append 512 Grid.page92160.price)).append 2048 Grid.page98304.price)
private theorem q664xRead30Ok : q664xRead30.Valid 2560 Sample.U := (((Grid.verified73728.2.append Grid.verified79872.2).append (Grid.verified86016.2.append Grid.verified92160.2)).append Grid.verified98304.2)
private def q664xRead31 : Source := (q664xRead30.block 9 0x80106010401020108010601040102010001)
private theorem q664xRead31Ok : q664xRead31.Valid 9 Sample.U := (q664xRead30Ok.block (m:=9) (code:=0x80106010401020108010601040102010001) (by decide +kernel))
private def q664xRead32 : Source := (((Grid.page70656.price.append 512 Grid.page76800.price).append 1024 (Grid.page82944.price.append 512 Grid.page89088.price)).append 2048 Grid.page95232.price)
private theorem q664xRead32Ok : q664xRead32.Valid 2560 Sample.U := (((Grid.verified70656.2.append Grid.verified76800.2).append (Grid.verified82944.2.append Grid.verified89088.2)).append Grid.verified95232.2)
private def q664xRead33 : Source := (q664xRead32.block 9 0x80006000400020008000600040002000000)
private theorem q664xRead33Ok : q664xRead33.Valid 9 Sample.U := (q664xRead32Ok.block (m:=9) (code:=0x80006000400020008000600040002000000) (by decide +kernel))
private def q664xRead34 : Source := (q664xRead32.block 9 0x80106010401020108010601040102010001)
private theorem q664xRead34Ok : q664xRead34.Valid 9 Sample.U := (q664xRead32Ok.block (m:=9) (code:=0x80106010401020108010601040102010001) (by decide +kernel))
private def q664xRead35 : Source := (Grid.page512.discount.pull 9 0x69349a4d269349a4d269)
private theorem q664xRead35Ok : q664xRead35.Valid 9 Sample.v :=
  (Grid.verified512.1.pullFull 9 0x69349a4d269349a4d269)
private def q664xRead36 : Source := (Grid.page0.discount.pull 9 0x8743a1d0ea150a8542a1)
private theorem q664xRead36Ok : q664xRead36.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x8743a1d0ea150a8542a1)
def q664xInput : Cubes := ⟨⟨⟨packedWord(9,43,288248518093570048,0x6000000000090000000000c0000000000c0000000006000000000090000000000c0000000000c00000000000000000000),true⟩,⟨packedWord(9,43,288250167361011712,0x6000000000090000000000c0000000000c0000000006000000000090000000000c0000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(9,0,288230422331200110,0x0),true⟩,⟨packedWord(9,0,288230436624851272,0x0),true⟩⟩,⟨⟨packedWord(9,48,288437616913678336,0xbb7c00000000bb7c00000000bb7c00000000bb7c00000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(9,49,288643758164017152,0x176f800000000bb7c000000005dbe000000002edf0000000000000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(9,38,288231200785432576,0x200000000080000000020000000008000000002000000000),true⟩,⟨packedWord(9,0,288231475663339520,0x0),true⟩⟩⟩
def q664xLeaf : LeafData := ⟨⟨⟨q664xRead2,q664xRead4⟩,⟨⟨packedWord(9,0,288230399505596416,0x0),true⟩,⟨q664xRead5,q664xRead6⟩⟩,⟨⟨packedWord(9,0,288231970658320384,0x0),true⟩,⟨q664xRead7,q664xRead8⟩⟩,⟨packedWord(9,0,288250367272216656,0x0),packedWord(9,0,288256554999992461,0x0)⟩,⟨q664xRead9,q664xRead11⟩,⟨⟨q664xRead12,⟨q664xRead13,q664xRead14⟩⟩,⟨q664xRead16,⟨q664xRead18,q664xRead19⟩⟩⟩,⟨q664xRead20,q664xRead22⟩,⟨q664xRead23,q664xRead25⟩,⟨⟨packedWord(9,0,288231475663339520,0x0),packedWord(9,41,288231475663339520,0x6e0a1bfe78dbf7a515b8000000000000000000000000000000)⟩,⟨packedWord(9,42,288239015321600760,0x13bcf2a70dd4ef3ca9c3753bcf2a70dd4ef3ca9c3740000000000abbe86a4bfd3bcf2a70dd4ef3ca9c3753bcf2a70dd),packedWord(9,44,288243519230760183,0xbd977eb13fbbd3b3d300d4bb9fe99465db4965abc22300000000000bdb1fabb05cbdb1d268c5abdb11db38eabdadf3dbf2b)⟩,⟨packedWord(9,30,288230378199600362,0x22caf62d2bb2efb79ba13cb43fa9e4d0fea79343fa9e4d0fea79343fa9e4),packedWord(9,32,288230379076187855,0xad63366bad63366bad63366bad63366bad63366b)⟩,⟨packedWord(9,40,288230376151711744,0xfde8e6f1be0000000000000000000000000000000000000000),true⟩,⟨packedWord(9,41,288236112203418045,0x9d39c7bb4a355c8553790d98b6025bc0000000001ac0f7c42d6d607be216b6b03df10b5b581ef885adac0f7c42d6),true⟩⟩⟩,⟨⟨q664xRead27,none⟩,⟨⟨q664xRead29,q664xRead31⟩,⟨q664xRead33,q664xRead34⟩,q664xRead35,q664xRead36,⟨packedWord(9,15,288231475663339561,0x1220c60737800001220c60737c140),packedWord(9,17,288231475663339708,0x14383778815e0000014383778815f246e)⟩,⟨packedWord(9,24,288233595896593250,0xab4639a972d7a1d345823791ab4639a972d7a1d345823791000000),packedWord(9,24,288233595898478960,0xab4647a972e4a1d35182379bab4647a972e4a1d35182379b000000)⟩,⟨packedWord(9,22,288233595905127318,0x297ee8a43b4e73b607e6f1697ee8a43b4e73b607e6f1400000),packedWord(9,22,288233595907013038,0x297eeba43b5a73b637e6f2297eeba43b5a73b637e6f2000000)⟩⟩,⟨⟨packedWord(9,30,288230378199600362,0x22caf62d2bb2efb79ba13cb43fa9e4d0fea79343fa9e4d0fea79343fa9e4),packedWord(9,32,288230379076187855,0xad63366bad63366bad63366bad63366bad63366b),packedWord(9,31,288230378560626483,0xbb1360230c105a498bec09d8a0cad1b14195a362832b46c506568d8a0cad1),packedWord(9,31,288230378560626484,0xbb1360230c105a498bec09d8a0cad1b14195a362832b46c506568d8a0cad1)⟩,⟨packedWord(9,34,288230422840490796,0x2f53fedfd964310e6a458234e4f03ff3413c0ffcd05964310e6a458234e7b76b21a9),packedWord(9,36,288230441635130919,0xd76fb65b5d76fb65b5d76fb65b5d76fb65b5d76fb65b5),packedWord(9,35,288230430663274105,0xfaf5df444142abd08cbf9a4374bcbc219797978432f2f2f0865e5e5e10cbcbcbc2197),packedWord(9,35,288230430663274106,0xfaf5df444142abd08cbf9a4374bcbc219797978432f2f2f0865e5e5e10cbcbcbc2197)⟩,⟨packedWord(9,19,288231475662889226,0x6da94d96d5a1d82ab3d6da94d96d5a1d82ab3d00000),packedWord(9,17,288231475663239051,0x18780c20d5d3c261cd8780c20d5d3c261cc0000),packedWord(9,18,288231475663126820,0x33cd2cd69b1584a15e33cd2cd69b1584a15e00000),packedWord(9,18,288231475663126821,0x33cd2cd69b1584a15e33cd2cd69b1584a15e00000)⟩,⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,⟨packedWord(9,25,288231475635124165,0x1ad000ad413bb64ff5c681707fad7598d4dfb2e645fe29ced74000000),packedWord(9,22,288231475660183360,0x2fec8bbc5e5eb61646ae7df00a92be7f3edc37295a84000000),packedWord(9,24,288231475653334680,0x97c7359608208d566268099b9810ff96f8259110b1769910000000),packedWord(9,24,288231475653334681,0x97c7359608208d566268099b9810ff96f8259110b1769910000000)⟩⟩,⟨packedWord(9,24,288233595896593250,0xab4639a972d7a1d345823791ab4639a972d7a1d345823791000000),packedWord(9,22,288233595907013038,0x297eeba43b5a73b637e6f2297eeba43b5a73b637e6f2000000),packedWord(9,23,288233595903250502,0x54608aa6f7833efe7601b23d4608aa6f7833efe7601b23800000),packedWord(9,23,288233595903250503,0x54608aa6f7833efe7601b23d4608aa6f7833efe7601b23800000)⟩,⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,⟨⟨packedWord(9,0,288250367272216656,0x0),packedWord(9,0,288256554999992461,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q664xLeafValid : q664xLeaf.Valid 9 := ⟨⟨⟨q664xRead2Ok,q664xRead4Ok⟩,⟨q664xRead5Ok,q664xRead6Ok⟩,⟨q664xRead7Ok,q664xRead8Ok⟩,⟨q664xRead9Ok,q664xRead11Ok⟩,⟨⟨q664xRead12Ok,⟨q664xRead13Ok,q664xRead14Ok⟩⟩,⟨q664xRead16Ok,⟨q664xRead18Ok,q664xRead19Ok⟩⟩⟩,⟨q664xRead20Ok,q664xRead22Ok⟩,⟨q664xRead23Ok,q664xRead25Ok⟩⟩,⟨⟨q664xRead27Ok,(by intro t ht; cases ht)⟩,⟨⟨q664xRead29Ok,q664xRead31Ok⟩,⟨q664xRead33Ok,q664xRead34Ok⟩,q664xRead35Ok,q664xRead36Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q664xCheck : Wide.crossing q664xLeaf 9 pMidFive .long q664xInput = true := by decide +kernel
theorem q664xDone  : Solved pMidFive .long 1 9 q664xInput := Wide.crossing_correct q664xLeafValid q664xCheck
end FreeOrder.FullInfo.Packed.GenFiveLong
