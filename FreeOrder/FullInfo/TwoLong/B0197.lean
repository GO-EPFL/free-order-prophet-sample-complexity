import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page36
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile49152
import FreeOrder.FullInfo.HighGrid.Tile65536
import FreeOrder.FullInfo.HighGrid.Tile71680
import FreeOrder.FullInfo.HighGrid.Tile73728
import FreeOrder.FullInfo.HighGrid.Tile77824
import FreeOrder.FullInfo.HighGrid.Tile83968
import FreeOrder.FullInfo.HighGrid.Tile89600
import FreeOrder.FullInfo.HighGrid.Tile90112
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page17
import FreeOrder.FullInfo.PriceGrid.Page20
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page26
import FreeOrder.FullInfo.PriceGrid.Page29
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
import FreeOrder.FullInfo.MiddleTwo
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenTwoLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q197xRead1 : Source := (((Grid.page92160.discount.append 512 Grid.page67584.discount).append 1024 (Grid.page73728.discount.append 512 Grid.page79872.discount)).append 2048 Grid.page86016.discount)
private theorem q197xRead1Ok : q197xRead1.Valid 2560 Sample.v := (((Grid.verified92160.1.append Grid.verified67584.1).append (Grid.verified73728.1.append Grid.verified79872.1)).append Grid.verified86016.1)
private def q197xRead2 : Source := (q197xRead1.block 8 0x8000000080006000400020000000000)
private theorem q197xRead2Ok : q197xRead2.Valid 8 Sample.v := (q197xRead1Ok.block (m:=8) (code:=0x8000000080006000400020000000000) (by decide +kernel))
private def q197xRead3 : Source := (((Grid.page98304.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q197xRead3Ok : q197xRead3.Valid 2560 Sample.v := (((Grid.verified98304.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q197xRead4 : Source := (q197xRead3.block 8 0x8000000080006000400020000000000)
private theorem q197xRead4Ok : q197xRead4.Valid 8 Sample.v := (q197xRead3Ok.block (m:=8) (code:=0x8000000080006000400020000000000) (by decide +kernel))
private def q197xRead5 : Source := (Grid.page0.discount.pull 8 0xc06030180c0604218)
private theorem q197xRead5Ok : q197xRead5.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0xc06030180c0604218)
private def q197xRead6 : Source := (Grid.page0.discount.pull 8 0xc86432190c8644419)
private theorem q197xRead6Ok : q197xRead6.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0xc86432190c8644419)
private def q197xRead7 : Source := ((Grid.page8192.discount.slice 276 1).append 1 (Grid.page7680.discount.pull 7 0x52e974ba5d2e974b))
private theorem q197xRead7Ok : q197xRead7.Valid 8 Sample.v :=
  ((Grid.verified8192.1.slice (i:=276) (m:=1) (by decide +kernel)).append (Grid.verified7680.1.pullFull 7 0x52e974ba5d2e974b))
private def q197xRead8 : Source := ((Grid.page8192.discount.slice 277 1).append 1 (Grid.page7680.discount.pull 7 0x532994ca6532994c))
private theorem q197xRead8Ok : q197xRead8.Valid 8 Sample.v :=
  ((Grid.verified8192.1.slice (i:=277) (m:=1) (by decide +kernel)).append (Grid.verified7680.1.pullFull 7 0x532994ca6532994c))
private def q197xRead9 : Source := ((Grid.page2048.discount.slice 276 1).append 1 (Grid.page1536.discount.pull 7 0x52e974ba5d2e974b))
private theorem q197xRead9Ok : q197xRead9.Valid 8 Sample.v :=
  ((Grid.verified2048.1.slice (i:=276) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.pullFull 7 0x52e974ba5d2e974b))
private def q197xRead10 : Source := (((Grid.page60928.discount.append 512 Grid.page48640.discount).append 1024 (Grid.page36352.discount.append 512 Grid.page42496.discount)).append 2048 ((Grid.page54784.discount.append 512 Grid.page24064.discount).append 1024 Grid.page17920.discount))
private theorem q197xRead10Ok : q197xRead10.Valid 3584 Sample.v := (((Grid.verified60928.1.append Grid.verified48640.1).append (Grid.verified36352.1.append Grid.verified42496.1)).append ((Grid.verified54784.1.append Grid.verified24064.1).append Grid.verified17920.1))
private def q197xRead11 : Source := (q197xRead10.block 8 0xdd40bd409d103d107d105d103c201d1)
private theorem q197xRead11Ok : q197xRead11.Valid 8 Sample.v := (q197xRead10Ok.block (m:=8) (code:=0xdd40bd409d103d107d105d103c201d1) (by decide +kernel))
private def q197xRead12 : Source := (((Grid.aux36864.phi.slice 46 1).append 1 (Grid.aux49152.phi.slice 61 1)).append 2 ((Grid.aux36864.phi.pull 4 0x170b85c2e).append 4 (Grid.aux73728.phi.pull 2 0x562b)))
private theorem q197xRead12Ok : q197xRead12.Valid 8 Sample.phi :=
  (((Grid.certified36864.phi.slice (i:=46) (m:=1) (by decide +kernel)).append (Grid.certified49152.phi.slice (i:=61) (m:=1) (by decide +kernel))).append ((Grid.certified36864.phi.short 4 0x170b85c2e (by decide +kernel)).append (Grid.certified73728.phi.short 2 0x562b (by decide +kernel))))
private def q197xRead13 : Source := (((Grid.aux36864.dphi.slice 46 1).append 1 (Grid.aux49152.dphi.slice 61 1)).append 2 ((Grid.aux36864.dphi.pull 4 0x170b85c2e).append 4 (Grid.aux73728.dphi.pull 2 0x562b)))
private theorem q197xRead13Ok : q197xRead13.Valid 8 Sample.dphi :=
  (((Grid.certified36864.dphi.slice (i:=46) (m:=1) (by decide +kernel)).append (Grid.certified49152.dphi.slice (i:=61) (m:=1) (by decide +kernel))).append ((Grid.certified36864.dphi.short 4 0x170b85c2e (by decide +kernel)).append (Grid.certified73728.dphi.short 2 0x562b (by decide +kernel))))
private def q197xRead14 : Source := (((Grid.aux36864.dphi.slice 47 1).append 1 (Grid.aux49152.dphi.slice 62 1)).append 2 ((Grid.aux36864.dphi.pull 4 0x178bc5e2f).append 4 (Grid.aux73728.dphi.pull 2 0x582c)))
private theorem q197xRead14Ok : q197xRead14.Valid 8 Sample.dphi :=
  (((Grid.certified36864.dphi.slice (i:=47) (m:=1) (by decide +kernel)).append (Grid.certified49152.dphi.slice (i:=62) (m:=1) (by decide +kernel))).append ((Grid.certified36864.dphi.short 4 0x178bc5e2f (by decide +kernel)).append (Grid.certified73728.dphi.short 2 0x582c (by decide +kernel))))
private def q197xRead15 : Source := (((Grid.aux89600.phi.append 256 Grid.aux90112.phi).append 512 (Grid.aux65536.phi.append 256 Grid.aux71680.phi)).append 1024 (Grid.aux77824.phi.append 256 Grid.aux83968.phi))
private theorem q197xRead15Ok : q197xRead15.Valid 1536 Sample.phi := (((Grid.certified89600.phi.append Grid.certified90112.phi).append (Grid.certified65536.phi.append Grid.certified71680.phi)).append (Grid.certified77824.phi.append Grid.certified83968.phi))
private def q197xRead16 : Source := (q197xRead15.block 8 0x5b501b505b504b503b502b501b500ec)
private theorem q197xRead16Ok : q197xRead16.Valid 8 Sample.phi := (q197xRead15Ok.block (m:=8) (code:=0x5b501b505b504b503b502b501b500ec) (by decide +kernel))
private def q197xRead17 : Source := (((Grid.aux89600.dphi.append 256 Grid.aux90112.dphi).append 512 (Grid.aux65536.dphi.append 256 Grid.aux71680.dphi)).append 1024 (Grid.aux77824.dphi.append 256 Grid.aux83968.dphi))
private theorem q197xRead17Ok : q197xRead17.Valid 1536 Sample.dphi := (((Grid.certified89600.dphi.append Grid.certified90112.dphi).append (Grid.certified65536.dphi.append Grid.certified71680.dphi)).append (Grid.certified77824.dphi.append Grid.certified83968.dphi))
private def q197xRead18 : Source := (q197xRead17.block 8 0x5b501b505b504b503b502b501b500ec)
private theorem q197xRead18Ok : q197xRead18.Valid 8 Sample.dphi := (q197xRead17Ok.block (m:=8) (code:=0x5b501b505b504b503b502b501b500ec) (by decide +kernel))
private def q197xRead19 : Source := (q197xRead17.block 8 0x5b601b605b604b603b602b601b600ed)
private theorem q197xRead19Ok : q197xRead19.Valid 8 Sample.dphi := (q197xRead17Ok.block (m:=8) (code:=0x5b601b605b604b603b602b601b600ed) (by decide +kernel))
private def q197xRead20 : Source := (((Grid.aux36864.sinc.slice 46 1).append 1 (Grid.aux49152.sinc.slice 61 1)).append 2 ((Grid.aux36864.sinc.pull 4 0x170b85c2e).append 4 (Grid.aux73728.sinc.pull 2 0x562b)))
private theorem q197xRead20Ok : q197xRead20.Valid 8 Sample.sinc :=
  (((Grid.certified36864.sinc.slice (i:=46) (m:=1) (by decide +kernel)).append (Grid.certified49152.sinc.slice (i:=61) (m:=1) (by decide +kernel))).append ((Grid.certified36864.sinc.short 4 0x170b85c2e (by decide +kernel)).append (Grid.certified73728.sinc.short 2 0x562b (by decide +kernel))))
private def q197xRead21 : Source := (((Grid.aux89600.sinc.append 256 Grid.aux90112.sinc).append 512 (Grid.aux65536.sinc.append 256 Grid.aux71680.sinc)).append 1024 (Grid.aux77824.sinc.append 256 Grid.aux83968.sinc))
private theorem q197xRead21Ok : q197xRead21.Valid 1536 Sample.sinc := (((Grid.certified89600.sinc.append Grid.certified90112.sinc).append (Grid.certified65536.sinc.append Grid.certified71680.sinc)).append (Grid.certified77824.sinc.append Grid.certified83968.sinc))
private def q197xRead22 : Source := (q197xRead21.block 8 0x5b601b605b604b603b602b601b600ed)
private theorem q197xRead22Ok : q197xRead22.Valid 8 Sample.sinc := (q197xRead21Ok.block (m:=8) (code:=0x5b601b605b604b603b602b601b600ed) (by decide +kernel))
private def q197xRead23 : Source := (((Grid.aux36864.th.slice 46 1).append 1 (Grid.aux49152.th.slice 61 1)).append 2 ((Grid.aux36864.th.pull 4 0x170b85c2e).append 4 (Grid.aux73728.th.pull 2 0x562b)))
private theorem q197xRead23Ok : q197xRead23.Valid 8 Sample.th :=
  (((Grid.certified36864.th.slice (i:=46) (m:=1) (by decide +kernel)).append (Grid.certified49152.th.slice (i:=61) (m:=1) (by decide +kernel))).append ((Grid.certified36864.th.short 4 0x170b85c2e (by decide +kernel)).append (Grid.certified73728.th.short 2 0x562b (by decide +kernel))))
private def q197xRead24 : Source := (((Grid.aux89600.th.append 256 Grid.aux90112.th).append 512 (Grid.aux65536.th.append 256 Grid.aux71680.th)).append 1024 (Grid.aux77824.th.append 256 Grid.aux83968.th))
private theorem q197xRead24Ok : q197xRead24.Valid 1536 Sample.th := (((Grid.certified89600.th.append Grid.certified90112.th).append (Grid.certified65536.th.append Grid.certified71680.th)).append (Grid.certified77824.th.append Grid.certified83968.th))
private def q197xRead25 : Source := (q197xRead24.block 8 0x5b601b605b604b603b602b601b600ed)
private theorem q197xRead25Ok : q197xRead25.Valid 8 Sample.th := (q197xRead24Ok.block (m:=8) (code:=0x5b601b605b604b603b602b601b600ed) (by decide +kernel))
private def q197xRead26 : Source := (((Grid.page95232.discount.append 512 Grid.page70656.discount).append 1024 (Grid.page76800.discount.append 512 Grid.page82944.discount)).append 2048 Grid.page89088.discount)
private theorem q197xRead26Ok : q197xRead26.Valid 2560 Sample.v := (((Grid.verified95232.1.append Grid.verified70656.1).append (Grid.verified76800.1.append Grid.verified82944.1)).append Grid.verified89088.1)
private def q197xRead27 : Source := (q197xRead26.block 8 0x8000000080006000400020000000000)
private theorem q197xRead27Ok : q197xRead27.Valid 8 Sample.v := (q197xRead26Ok.block (m:=8) (code:=0x8000000080006000400020000000000) (by decide +kernel))
private def q197xRead28 : Source := (((Grid.page92160.price.append 512 Grid.page67584.price).append 1024 (Grid.page73728.price.append 512 Grid.page79872.price)).append 2048 Grid.page86016.price)
private theorem q197xRead28Ok : q197xRead28.Valid 2560 Sample.U := (((Grid.verified92160.2.append Grid.verified67584.2).append (Grid.verified73728.2.append Grid.verified79872.2)).append Grid.verified86016.2)
private def q197xRead29 : Source := (q197xRead28.block 8 0x8000000080006000400020000000000)
private theorem q197xRead29Ok : q197xRead29.Valid 8 Sample.U := (q197xRead28Ok.block (m:=8) (code:=0x8000000080006000400020000000000) (by decide +kernel))
private def q197xRead30 : Source := (((Grid.page98304.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 Grid.page92160.price)
private theorem q197xRead30Ok : q197xRead30.Valid 2560 Sample.U := (((Grid.verified98304.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append Grid.verified92160.2)
private def q197xRead31 : Source := (q197xRead30.block 8 0x8010001080106010401020100010001)
private theorem q197xRead31Ok : q197xRead31.Valid 8 Sample.U := (q197xRead30Ok.block (m:=8) (code:=0x8010001080106010401020100010001) (by decide +kernel))
private def q197xRead32 : Source := (((Grid.page95232.price.append 512 Grid.page70656.price).append 1024 (Grid.page76800.price.append 512 Grid.page82944.price)).append 2048 Grid.page89088.price)
private theorem q197xRead32Ok : q197xRead32.Valid 2560 Sample.U := (((Grid.verified95232.2.append Grid.verified70656.2).append (Grid.verified76800.2.append Grid.verified82944.2)).append Grid.verified89088.2)
private def q197xRead33 : Source := (q197xRead32.block 8 0x8000000080006000400020000000000)
private theorem q197xRead33Ok : q197xRead33.Valid 8 Sample.U := (q197xRead32Ok.block (m:=8) (code:=0x8000000080006000400020000000000) (by decide +kernel))
private def q197xRead34 : Source := (q197xRead32.block 8 0x8010001080106010401020100010001)
private theorem q197xRead34Ok : q197xRead34.Valid 8 Sample.U := (q197xRead32Ok.block (m:=8) (code:=0x8010001080106010401020100010001) (by decide +kernel))
private def q197xRead35 : Source := (Grid.page0.discount.pull 8 0x70381c0e070381c0b3)
private theorem q197xRead35Ok : q197xRead35.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x70381c0e070381c0b3)
private def q197xRead36 : Source := (Grid.page0.discount.pull 8 0x188604c26130986626)
private theorem q197xRead36Ok : q197xRead36.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x188604c26130986626)
def q197xInput : Cubes := ⟨⟨⟨packedWord(8,43,288248518093570048,0x90000000001800000000024000000000300000000003000000000000000000003000000000060000000000),true⟩,⟨packedWord(8,43,288250167361011712,0x90000000001800000000024000000000300000000003000000000000000000003000000000060000000000),true⟩⟩,⟨⟨packedWord(8,33,288230389345851277,0x20c49ba5e00000000),true⟩,⟨packedWord(8,33,288230393743897788,0x83126e984189374c20c49ba610624dd3083126e984189374c20c49ba6000000000),true⟩⟩,⟨⟨packedWord(8,50,289056040664694784,0xbb7c000000002edf000000000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(8,51,289880605666050048,0xbb7c00000000176f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(8,40,288230376151711744,0x8000000000c000000000c000000000c000000000c000000000c000000000c000000000),true⟩,⟨packedWord(8,0,288231475663339520,0x0),true⟩⟩⟩
def q197xLeaf : LeafData := ⟨⟨⟨q197xRead2,q197xRead4⟩,⟨⟨packedWord(8,32,288230382594162688,0x9000000000000000),true⟩,⟨q197xRead5,q197xRead6⟩⟩,⟨⟨packedWord(8,37,288232526588149760,0x1c90000000),true⟩,⟨q197xRead7,q197xRead8⟩⟩,⟨packedWord(8,44,288285351733099344,0xc8000000b09),packedWord(8,45,288299095628449370,0xa6aaaaaabb9d35555555dce9aaaaaaaee74d555555773a6aaaaaabb9d35555555dcc000000000014d555555773)⟩,⟨q197xRead9,q197xRead11⟩,⟨⟨q197xRead12,⟨q197xRead13,q197xRead14⟩⟩,⟨q197xRead16,⟨q197xRead18,q197xRead19⟩⟩⟩,⟨q197xRead20,q197xRead22⟩,⟨q197xRead23,q197xRead25⟩,⟨⟨packedWord(8,28,288231475663339520,0x842adcc06945630000002000002a000035400042e6000002a0000000),packedWord(8,38,288231996649171194,0xcacd8c32d72b3630cb5cacd8c32d72b3630cb5cacd8c32d72b3630cb5cacd8c32d4000000000)⟩,⟨packedWord(8,44,288264022298809474,0x948b0d4833e),packedWord(8,45,288299095199846574,0x9f44c9a2a705280838626f29aace9dd0d94d54cf2049ba6a6b660d03d34b156ee4f0000000000014d56d30dcf1)⟩,⟨packedWord(8,28,288230376750243142,0x29ad22b00000007fd6cf77fd6cf79268921d576430be449c27fd6cf7),packedWord(8,30,288230376884292158,0xae6d9deeb9b677bae6d9deeb9b677bae6d9deeb9b677b)⟩,⟨packedWord(8,0,288230376151711744,0x0),true⟩,⟨packedWord(8,42,288241096054360290,0x59833ef018c9e18810e5f2786204397bf1ea25f7126dfc41e1173d5b64e7d1b2786204397),true⟩⟩⟩,⟨⟨q197xRead27,none⟩,⟨⟨q197xRead29,q197xRead31⟩,⟨q197xRead33,q197xRead34⟩,q197xRead35,q197xRead36,⟨packedWord(8,15,288231475663339561,0x122000004883181cdf05000000000),packedWord(8,17,288231475663339708,0x14380000050e0dde2057c91b800000000)⟩,⟨packedWord(8,24,288233595896593250,0xa972d7ab4639a972d7a1d345823791000000ab4639ab4639),packedWord(8,24,288233595898478960,0xa972e4ab4647a972e4a1d35182379b000000ab4647ab4647)⟩,⟨packedWord(8,22,288233595905127318,0xa43b4e97ee8a43b4e73b607e6f1400000a5fba297ee8),packedWord(8,22,288233595907013038,0xa43b5a97eeba43b5a73b637e6f2000000a5fbae97eeb)⟩⟩,⟨⟨packedWord(8,28,288230376750243142,0x29ad22b00000007fd6cf77fd6cf79268921d576430be449c27fd6cf7),packedWord(8,30,288230376884292158,0xae6d9deeb9b677bae6d9deeb9b677bae6d9deeb9b677b),packedWord(8,29,288230376810517976,0xc38d43000000025e0fbdd2f07dee9fb139ade079e2ec9c96cf2f07dee),packedWord(8,29,288230376810517977,0xc38d43000000025e0fbdd2f07dee9fb139ade079e2ec9c96cf2f07dee)⟩,⟨packedWord(8,34,288230423864894714,0x31806b9600000000031806b961a9a60d39ac878805be923001d0000000000dd61a2a),packedWord(8,36,288230433988782195,0xc1ae0a050c1ae0a050c1ae0a050c1ae0a05063410087dc1ae0a050),packedWord(8,35,288230428441320445,0xe68e3ba200000000206803d53cdc4dd65bb82c5324faff785dc8432ebef9318ee9b7b),packedWord(8,35,288230428441320446,0xe68e3ba200000000206803d53cdc4dd65bb82c5324faff785dc8432ebef9318ee9b7b)⟩,⟨packedWord(8,19,288231475662889226,0xd96d5b6a5365b568760aacf4000036d4a6da94),packedWord(8,17,288231475663239051,0xc20d61e03083574f09873000030f018780),packedWord(8,18,288231475663126820,0xcd69b3cd2cd69b1584a15e00000cf34b3cd2),packedWord(8,18,288231475663126821,0xcd69b3cd2cd69b1584a15e00000cf34b3cd2)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨packedWord(8,27,288231475563006978,0xbca55237d6d872f3ed36da55ed890ac3740000002fb82ca5f6aba6),packedWord(8,24,288231475650765216,0xbb9be7beee02bdbcc7b652e7950f6a000000bf661dbf661d),packedWord(8,26,288231475626331793,0x8ac3d2a319a4f8b7c3fa1663406bc95380000008c9f862325121),packedWord(8,26,288231475626331794,0x8ac3d2a319a4f8b7c3fa1663406bc95380000008c9f862325121)⟩⟩,⟨packedWord(8,24,288233595896593250,0xa972d7ab4639a972d7a1d345823791000000ab4639ab4639),packedWord(8,22,288233595907013038,0xa43b5a97eeba43b5a73b637e6f2000000a5fbae97eeb),packedWord(8,23,288233595903250502,0xa6f78351822a9bde0cfbf9d806c8e000002a304554608a),packedWord(8,23,288233595903250503,0xa6f78351822a9bde0cfbf9d806c8e000002a304554608a)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨⟨packedWord(8,44,288285351733099344,0xc8000000b09),packedWord(8,45,288299095628449370,0xa6aaaaaabb9d35555555dce9aaaaaaaee74d555555773a6aaaaaabb9d35555555dcc000000000014d555555773),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q197xLeafValid : q197xLeaf.Valid 8 := ⟨⟨⟨q197xRead2Ok,q197xRead4Ok⟩,⟨q197xRead5Ok,q197xRead6Ok⟩,⟨q197xRead7Ok,q197xRead8Ok⟩,⟨q197xRead9Ok,q197xRead11Ok⟩,⟨⟨q197xRead12Ok,⟨q197xRead13Ok,q197xRead14Ok⟩⟩,⟨q197xRead16Ok,⟨q197xRead18Ok,q197xRead19Ok⟩⟩⟩,⟨q197xRead20Ok,q197xRead22Ok⟩,⟨q197xRead23Ok,q197xRead25Ok⟩⟩,⟨⟨q197xRead27Ok,(by intro t ht; cases ht)⟩,⟨⟨q197xRead29Ok,q197xRead31Ok⟩,⟨q197xRead33Ok,q197xRead34Ok⟩,q197xRead35Ok,q197xRead36Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q197xCheck : Wide.crossing q197xLeaf 8 pMiddleTwo .long q197xInput = true := by decide +kernel
theorem q197xDone  : Solved pMiddleTwo .long 1 8 q197xInput := Wide.crossing_correct q197xLeafValid q197xCheck
end FreeOrder.FullInfo.Packed.GenTwoLong
