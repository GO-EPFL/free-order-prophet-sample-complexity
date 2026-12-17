import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page36
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile65536
import FreeOrder.FullInfo.HighGrid.Tile71680
import FreeOrder.FullInfo.HighGrid.Tile73728
import FreeOrder.FullInfo.HighGrid.Tile77824
import FreeOrder.FullInfo.HighGrid.Tile83968
import FreeOrder.FullInfo.HighGrid.Tile90112
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page05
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
namespace FreeOrder.FullInfo.Packed.GenTwoPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q32xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q32xRead1Ok : q32xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q32xRead2 : Source := (q32xRead1.block 8 0x8000600040008000600040002000000)
private theorem q32xRead2Ok : q32xRead2.Valid 8 Sample.v := (q32xRead1Ok.block (m:=8) (code:=0x8000600040008000600040002000000) (by decide +kernel))
private def q32xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q32xRead3Ok : q32xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q32xRead4 : Source := (q32xRead3.block 8 0x8000600040008000600040002000000)
private theorem q32xRead4Ok : q32xRead4.Valid 8 Sample.v := (q32xRead3Ok.block (m:=8) (code:=0x8000600040008000600040002000000) (by decide +kernel))
private def q32xRead5 : Source := (Grid.page0.discount.pull 8 0xc06030180c0603018)
private theorem q32xRead5Ok : q32xRead5.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0xc06030180c0603018)
private def q32xRead6 : Source := (Grid.page0.discount.pull 8 0xc86432190c8643219)
private theorem q32xRead6Ok : q32xRead6.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0xc86432190c8643219)
private def q32xRead7 : Source := (Grid.page7680.discount.pull 8 0xa5d2e974ba5d2e974b)
private theorem q32xRead7Ok : q32xRead7.Valid 8 Sample.v :=
  (Grid.verified7680.1.pullFull 8 0xa5d2e974ba5d2e974b)
private def q32xRead8 : Source := (Grid.page7680.discount.pull 8 0xa6532994ca6532994c)
private theorem q32xRead8Ok : q32xRead8.Valid 8 Sample.v :=
  (Grid.verified7680.1.pullFull 8 0xa6532994ca6532994c)
private def q32xRead9 : Source := (Grid.page1536.discount.pull 8 0xa5d2e974ba5d2e974b)
private theorem q32xRead9Ok : q32xRead9.Valid 8 Sample.v :=
  (Grid.verified1536.1.pullFull 8 0xa5d2e974ba5d2e974b)
private def q32xRead10 : Source := (((Grid.page36352.discount.append 512 Grid.page42496.discount).append 1024 (Grid.page48640.discount.append 512 Grid.page54784.discount)).append 2048 ((Grid.page60928.discount.append 512 Grid.page11776.discount).append 1024 (Grid.page17920.discount.append 512 Grid.page24064.discount)))
private theorem q32xRead10Ok : q32xRead10.Valid 4096 Sample.v := (((Grid.verified36352.1.append Grid.verified42496.1).append (Grid.verified48640.1.append Grid.verified54784.1)).append ((Grid.verified60928.1.append Grid.verified11776.1).append (Grid.verified17920.1.append Grid.verified24064.1)))
private def q32xRead11 : Source := (q32xRead10.block 8 0xfd40dd40bd409d107d105d103d101d1)
private theorem q32xRead11Ok : q32xRead11.Valid 8 Sample.v := (q32xRead10Ok.block (m:=8) (code:=0xfd40dd40bd409d107d105d103d101d1) (by decide +kernel))
private def q32xRead12 : Source := ((Grid.aux36864.phi.pull 5 0x2e170b85c2e).append 5 (Grid.aux73728.phi.pull 3 0xac562b))
private theorem q32xRead12Ok : q32xRead12.Valid 8 Sample.phi :=
  ((Grid.certified36864.phi.short 5 0x2e170b85c2e (by decide +kernel)).append (Grid.certified73728.phi.short 3 0xac562b (by decide +kernel)))
private def q32xRead13 : Source := ((Grid.aux36864.dphi.pull 5 0x2e170b85c2e).append 5 (Grid.aux73728.dphi.pull 3 0xac562b))
private theorem q32xRead13Ok : q32xRead13.Valid 8 Sample.dphi :=
  ((Grid.certified36864.dphi.short 5 0x2e170b85c2e (by decide +kernel)).append (Grid.certified73728.dphi.short 3 0xac562b (by decide +kernel)))
private def q32xRead14 : Source := ((Grid.aux36864.dphi.pull 5 0x2f178bc5e2f).append 5 (Grid.aux73728.dphi.pull 3 0xb0582c))
private theorem q32xRead14Ok : q32xRead14.Valid 8 Sample.dphi :=
  ((Grid.certified36864.dphi.short 5 0x2f178bc5e2f (by decide +kernel)).append (Grid.certified73728.dphi.short 3 0xb0582c (by decide +kernel)))
private def q32xRead15 : Source := (((Grid.aux65536.phi.append 256 Grid.aux71680.phi).append 512 (Grid.aux77824.phi.append 256 Grid.aux83968.phi)).append 1024 Grid.aux90112.phi)
private theorem q32xRead15Ok : q32xRead15.Valid 1280 Sample.phi := (((Grid.certified65536.phi.append Grid.certified71680.phi).append (Grid.certified77824.phi.append Grid.certified83968.phi)).append Grid.certified90112.phi)
private def q32xRead16 : Source := (q32xRead15.block 8 0x4b503b502b504b503b502b501b500b5)
private theorem q32xRead16Ok : q32xRead16.Valid 8 Sample.phi := (q32xRead15Ok.block (m:=8) (code:=0x4b503b502b504b503b502b501b500b5) (by decide +kernel))
private def q32xRead17 : Source := (((Grid.aux65536.dphi.append 256 Grid.aux71680.dphi).append 512 (Grid.aux77824.dphi.append 256 Grid.aux83968.dphi)).append 1024 Grid.aux90112.dphi)
private theorem q32xRead17Ok : q32xRead17.Valid 1280 Sample.dphi := (((Grid.certified65536.dphi.append Grid.certified71680.dphi).append (Grid.certified77824.dphi.append Grid.certified83968.dphi)).append Grid.certified90112.dphi)
private def q32xRead18 : Source := (q32xRead17.block 8 0x4b503b502b504b503b502b501b500b5)
private theorem q32xRead18Ok : q32xRead18.Valid 8 Sample.dphi := (q32xRead17Ok.block (m:=8) (code:=0x4b503b502b504b503b502b501b500b5) (by decide +kernel))
private def q32xRead19 : Source := (q32xRead17.block 8 0x4b603b602b604b603b602b601b600b6)
private theorem q32xRead19Ok : q32xRead19.Valid 8 Sample.dphi := (q32xRead17Ok.block (m:=8) (code:=0x4b603b602b604b603b602b601b600b6) (by decide +kernel))
private def q32xRead20 : Source := ((Grid.aux36864.sinc.pull 5 0x2e170b85c2e).append 5 (Grid.aux73728.sinc.pull 3 0xac562b))
private theorem q32xRead20Ok : q32xRead20.Valid 8 Sample.sinc :=
  ((Grid.certified36864.sinc.short 5 0x2e170b85c2e (by decide +kernel)).append (Grid.certified73728.sinc.short 3 0xac562b (by decide +kernel)))
private def q32xRead21 : Source := (((Grid.aux65536.sinc.append 256 Grid.aux71680.sinc).append 512 (Grid.aux77824.sinc.append 256 Grid.aux83968.sinc)).append 1024 Grid.aux90112.sinc)
private theorem q32xRead21Ok : q32xRead21.Valid 1280 Sample.sinc := (((Grid.certified65536.sinc.append Grid.certified71680.sinc).append (Grid.certified77824.sinc.append Grid.certified83968.sinc)).append Grid.certified90112.sinc)
private def q32xRead22 : Source := (q32xRead21.block 8 0x4b603b602b604b603b602b601b600b6)
private theorem q32xRead22Ok : q32xRead22.Valid 8 Sample.sinc := (q32xRead21Ok.block (m:=8) (code:=0x4b603b602b604b603b602b601b600b6) (by decide +kernel))
private def q32xRead23 : Source := ((Grid.aux36864.th.pull 5 0x2e170b85c2e).append 5 (Grid.aux73728.th.pull 3 0xac562b))
private theorem q32xRead23Ok : q32xRead23.Valid 8 Sample.th :=
  ((Grid.certified36864.th.short 5 0x2e170b85c2e (by decide +kernel)).append (Grid.certified73728.th.short 3 0xac562b (by decide +kernel)))
private def q32xRead24 : Source := (((Grid.aux65536.th.append 256 Grid.aux71680.th).append 512 (Grid.aux77824.th.append 256 Grid.aux83968.th)).append 1024 Grid.aux90112.th)
private theorem q32xRead24Ok : q32xRead24.Valid 1280 Sample.th := (((Grid.certified65536.th.append Grid.certified71680.th).append (Grid.certified77824.th.append Grid.certified83968.th)).append Grid.certified90112.th)
private def q32xRead25 : Source := (q32xRead24.block 8 0x4b603b602b604b603b602b601b600b6)
private theorem q32xRead25Ok : q32xRead25.Valid 8 Sample.th := (q32xRead24Ok.block (m:=8) (code:=0x4b603b602b604b603b602b601b600b6) (by decide +kernel))
private def q32xRead26 : Source := (((Grid.page70656.discount.append 512 Grid.page76800.discount).append 1024 (Grid.page82944.discount.append 512 Grid.page89088.discount)).append 2048 Grid.page95232.discount)
private theorem q32xRead26Ok : q32xRead26.Valid 2560 Sample.v := (((Grid.verified70656.1.append Grid.verified76800.1).append (Grid.verified82944.1.append Grid.verified89088.1)).append Grid.verified95232.1)
private def q32xRead27 : Source := (q32xRead26.block 8 0x8000600040008000600040002000000)
private theorem q32xRead27Ok : q32xRead27.Valid 8 Sample.v := (q32xRead26Ok.block (m:=8) (code:=0x8000600040008000600040002000000) (by decide +kernel))
private def q32xRead28 : Source := (((Grid.page67584.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 Grid.page92160.price)
private theorem q32xRead28Ok : q32xRead28.Valid 2560 Sample.U := (((Grid.verified67584.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append Grid.verified92160.2)
private def q32xRead29 : Source := (q32xRead28.block 8 0x8000600040008000600040002000000)
private theorem q32xRead29Ok : q32xRead29.Valid 8 Sample.U := (q32xRead28Ok.block (m:=8) (code:=0x8000600040008000600040002000000) (by decide +kernel))
private def q32xRead30 : Source := (((Grid.page73728.price.append 512 Grid.page79872.price).append 1024 (Grid.page86016.price.append 512 Grid.page92160.price)).append 2048 Grid.page98304.price)
private theorem q32xRead30Ok : q32xRead30.Valid 2560 Sample.U := (((Grid.verified73728.2.append Grid.verified79872.2).append (Grid.verified86016.2.append Grid.verified92160.2)).append Grid.verified98304.2)
private def q32xRead31 : Source := (q32xRead30.block 8 0x8010601040108010601040102010001)
private theorem q32xRead31Ok : q32xRead31.Valid 8 Sample.U := (q32xRead30Ok.block (m:=8) (code:=0x8010601040108010601040102010001) (by decide +kernel))
private def q32xRead32 : Source := (((Grid.page70656.price.append 512 Grid.page76800.price).append 1024 (Grid.page82944.price.append 512 Grid.page89088.price)).append 2048 Grid.page95232.price)
private theorem q32xRead32Ok : q32xRead32.Valid 2560 Sample.U := (((Grid.verified70656.2.append Grid.verified76800.2).append (Grid.verified82944.2.append Grid.verified89088.2)).append Grid.verified95232.2)
private def q32xRead33 : Source := (q32xRead32.block 8 0x8000600040008000600040002000000)
private theorem q32xRead33Ok : q32xRead33.Valid 8 Sample.U := (q32xRead32Ok.block (m:=8) (code:=0x8000600040008000600040002000000) (by decide +kernel))
private def q32xRead34 : Source := (q32xRead32.block 8 0x8010601040108010601040102010001)
private theorem q32xRead34Ok : q32xRead34.Valid 8 Sample.U := (q32xRead32Ok.block (m:=8) (code:=0x8010601040108010601040102010001) (by decide +kernel))
private def q32xRead35 : Source := (((Grid.page2560.discount.pull 2 0x3bf5a).append 2 (Grid.page3072.discount.pull 3 0x201008)).append 5 (Grid.page2048.discount.pull 3 0x59e26bc))
private theorem q32xRead35Ok : q32xRead35.Valid 8 Sample.v :=
  (((Grid.verified2560.1.pullFull 2 0x3bf5a).append (Grid.verified3072.1.pullFull 3 0x201008)).append (Grid.verified2048.1.pullFull 3 0x59e26bc))
private def q32xRead36 : Source := (Grid.page0.discount.pull 8 0x1a8d5fc351a8d46a35)
private theorem q32xRead36Ok : q32xRead36.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x1a8d5fc351a8d46a35)
def q32xInput : Cubes := ⟨⟨⟨packedWord(8,43,288248518093570048,0xc00000000012000000000180000000006000000000090000000000c0000000000c00000000000000000000),true⟩,⟨packedWord(8,43,288250167361011712,0xc00000000012000000000180000000006000000000090000000000c0000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(8,0,288230389345851277,0x0),true⟩,⟨packedWord(8,0,288230398141944300,0x0),true⟩⟩,⟨⟨packedWord(8,50,289056040664694784,0xbb7c000000002edf000000000bb7c00000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(8,51,289880605666050048,0xbb7c00000000176f8000000002edf0000000000000000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(8,0,288231475663339520,0x0),true⟩,⟨packedWord(8,0,288256764430778368,0x0),true⟩⟩⟩
def q32xLeaf : LeafData := ⟨⟨⟨q32xRead2,q32xRead4⟩,⟨⟨packedWord(8,0,288230382594162688,0x0),true⟩,⟨q32xRead5,q32xRead6⟩⟩,⟨⟨packedWord(8,0,288232526588149760,0x0),true⟩,⟨q32xRead7,q32xRead8⟩⟩,⟨packedWord(8,0,288285351733099344,0x0),packedWord(8,0,288322002120695245,0x0)⟩,⟨q32xRead9,q32xRead11⟩,⟨⟨q32xRead12,⟨q32xRead13,q32xRead14⟩⟩,⟨q32xRead16,⟨q32xRead18,q32xRead19⟩⟩⟩,⟨q32xRead20,q32xRead22⟩,⟨q32xRead23,q32xRead25⟩,⟨⟨packedWord(8,32,288231475663339520,0x6945630842adcca650e2d900000000000000020000002a00000354000042e6),packedWord(8,0,288232214407148975,0x0)⟩,⟨packedWord(8,0,288264022298809474,0x0),packedWord(8,42,288317613008957811,0xf2275c9a3df1115c5341b00000000003fde9c1bc2cff78f7f1e9ffdc982e3d6ff54d73e50bfb41ec9877)⟩,⟨packedWord(8,28,288230376750243142,0x29ad22b59eaf677fd6cf77fd6cf77fd6cf79268921d576430),packedWord(8,30,288230376884292158,0x2b9b677bae6d9deeb9b677bae6d9deeb9b677b)⟩,⟨packedWord(8,0,288230376151711744,0x0),true⟩,⟨packedWord(8,42,288240697289650895,0x2d96de618ac5cd83a961300000000003845e5ad9aae11796b66ab845e5ad9aad654b104f5ecad47c772a),true⟩⟩⟩,⟨⟨q32xRead27,none⟩,⟨⟨q32xRead29,q32xRead31⟩,⟨q32xRead33,q32xRead34⟩,q32xRead35,q32xRead36,⟨packedWord(8,15,288231475663339561,0x24418c000001220c60737c140),packedWord(8,17,288231475663339708,0xa1c1bbc0000014383778815f246e)⟩,⟨packedWord(8,24,288233595896593250,0xab4639a972d7a1d345ab4639a972d7a1d345823791000000),packedWord(8,24,288233595898478960,0xab4647a972e4a1d351ab4647a972e4a1d35182379b000000)⟩,⟨packedWord(8,22,288233595905127318,0xa5fba290ed39ced8297ee8a43b4e73b607e6f1400000),packedWord(8,22,288233595907013038,0xa5fbae90ed69ced8e97eeba43b5a73b637e6f2000000)⟩⟩,⟨⟨packedWord(8,28,288230376750243142,0x29ad22b59eaf677fd6cf77fd6cf77fd6cf79268921d576430),packedWord(8,30,288230376884292158,0x2b9b677bae6d9deeb9b677bae6d9deeb9b677b),packedWord(8,29,288230376810517976,0x61c6a1865bbe392f07dee9783ef74bc1f7ba7ec4e6b781e78b),packedWord(8,29,288230376810517977,0x61c6a1865bbe392f07dee9783ef74bc1f7ba7ec4e6b781e78b)⟩,⟨packedWord(8,34,288230423864894714,0xc601ae586a69834e40000000031806b961a9a60d39ac878805be923001d),packedWord(8,36,288230433988782195,0xc1ae0a050c1ae0a050c1ae0a050c1ae0a050c1ae0a050),packedWord(8,35,288230428441320445,0x1cd1c774477b491ea949ede55981a00f54f37137596ee0b14c93ebfde1772),packedWord(8,35,288230428441320446,0x1cd1c774477b491ea949ede55981a00f54f37137596ee0b14c93ebfde1772)⟩,⟨packedWord(8,19,288231475662889226,0xdb529b2dab43b06da94d96d5a1d82ab3d00000),packedWord(8,17,288231475663239051,0xc3c06106ae9e18780c20d5d3c261cc0000),packedWord(8,18,288231475663126820,0xcf34b35a6c56133cd2cd69b1584a15e00000),packedWord(8,18,288231475663126821,0xcf34b35a6c56133cd2cd69b1584a15e00000)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨packedWord(8,27,288231475563006978,0xbeb6c39794aa46d03ab3df6aba6bcfb4db6957b6242b0dd0000000),packedWord(8,24,288231475650765216,0xbeee02bb9be7accaaebf661dbdbcc7b652e7950f6a000000),packedWord(8,26,288231475626331793,0x8c6693e2b0f4a82c8ada3251218b7c3fa1663406bc9538000000),packedWord(8,26,288231475626331794,0x8c6693e2b0f4a82c8ada3251218b7c3fa1663406bc9538000000)⟩⟩,⟨packedWord(8,24,288233595896593250,0xab4639a972d7a1d345ab4639a972d7a1d345823791000000),packedWord(8,22,288233595907013038,0xa5fbae90ed69ced8e97eeba43b5a73b637e6f2000000),packedWord(8,23,288233595903250502,0xa8c1154def067dfced4608aa6f7833efe7601b23800000),packedWord(8,23,288233595903250503,0xa8c1154def067dfced4608aa6f7833efe7601b23800000)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨⟨packedWord(8,0,288285351733099344,0x0),packedWord(8,0,288322002120695245,0x0),packedWord(8,0,288299095628449369,0x0),packedWord(8,0,288299095628449370,0x0)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q32xLeafValid : q32xLeaf.Valid 8 := ⟨⟨⟨q32xRead2Ok,q32xRead4Ok⟩,⟨q32xRead5Ok,q32xRead6Ok⟩,⟨q32xRead7Ok,q32xRead8Ok⟩,⟨q32xRead9Ok,q32xRead11Ok⟩,⟨⟨q32xRead12Ok,⟨q32xRead13Ok,q32xRead14Ok⟩⟩,⟨q32xRead16Ok,⟨q32xRead18Ok,q32xRead19Ok⟩⟩⟩,⟨q32xRead20Ok,q32xRead22Ok⟩,⟨q32xRead23Ok,q32xRead25Ok⟩⟩,⟨⟨q32xRead27Ok,(by intro t ht; cases ht)⟩,⟨⟨q32xRead29Ok,q32xRead31Ok⟩,⟨q32xRead33Ok,q32xRead34Ok⟩,q32xRead35Ok,q32xRead36Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q32xCheck : Wide.direct q32xLeaf 8 pMiddleTwo .post q32xInput = true := by decide +kernel
theorem q32xDone  : Solved pMiddleTwo .post 1 8 q32xInput := Wide.direct_correct q32xLeafValid q32xCheck
end FreeOrder.FullInfo.Packed.GenTwoPost
