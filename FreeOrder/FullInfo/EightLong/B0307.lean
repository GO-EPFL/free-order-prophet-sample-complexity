import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile49152
import FreeOrder.FullInfo.HighGrid.Tile62976
import FreeOrder.FullInfo.HighGrid.Tile65536
import FreeOrder.FullInfo.HighGrid.Tile69120
import FreeOrder.FullInfo.HighGrid.Tile75264
import FreeOrder.FullInfo.HighGrid.Tile81408
import FreeOrder.FullInfo.HighGrid.Tile87552
import FreeOrder.FullInfo.HighGrid.Tile93696
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page14
import FreeOrder.FullInfo.PriceGrid.Page15
import FreeOrder.FullInfo.PriceGrid.Page17
import FreeOrder.FullInfo.PriceGrid.Page20
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page30
import FreeOrder.FullInfo.PriceGrid.Page31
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
import FreeOrder.FullInfo.MidEightPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenEightLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q307xRead1 : Source := (((Grid.page61440.discount.append 512 Grid.page67584.discount).append 1024 (Grid.page73728.discount.append 512 Grid.page79872.discount)).append 2048 (Grid.page86016.discount.append 512 Grid.page92160.discount))
private theorem q307xRead1Ok : q307xRead1.Valid 3072 Sample.v := (((Grid.verified61440.1.append Grid.verified67584.1).append (Grid.verified73728.1.append Grid.verified79872.1)).append (Grid.verified86016.1.append Grid.verified92160.1))
private def q307xRead2 : Source := (q307xRead1.block 10 0xa000800060004000a0008000600040002000000)
private theorem q307xRead2Ok : q307xRead2.Valid 10 Sample.v := (q307xRead1Ok.block (m:=10) (code:=0xa000800060004000a0008000600040002000000) (by decide +kernel))
private def q307xRead3 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 (Grid.page92160.discount.append 512 Grid.page98304.discount))
private theorem q307xRead3Ok : q307xRead3.Valid 3072 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append (Grid.verified92160.1.append Grid.verified98304.1))
private def q307xRead4 : Source := (q307xRead3.block 10 0xa000800060004000a0008000600040002000000)
private theorem q307xRead4Ok : q307xRead4.Valid 10 Sample.v := (q307xRead3Ok.block (m:=10) (code:=0xa000800060004000a0008000600040002000000) (by decide +kernel))
private def q307xRead5 : Source := (Grid.page0.discount.pull 10 0x16ab55aad56ab55aad56ab5)
private theorem q307xRead5Ok : q307xRead5.Valid 10 Sample.v :=
  (Grid.verified0.1.pullFull 10 0x16ab55aad56ab55aad56ab5)
private def q307xRead6 : Source := (Grid.page0.discount.pull 10 0x16cb65b2d96cb65b2d96cb6)
private theorem q307xRead6Ok : q307xRead6.Valid 10 Sample.v :=
  (Grid.verified0.1.pullFull 10 0x16cb65b2d96cb65b2d96cb6)
private def q307xRead7 : Source := (Grid.page4096.discount.pull 10 0x3e9f4fa7d3e9f4fa7d3e9f4)
private theorem q307xRead7Ok : q307xRead7.Valid 10 Sample.v :=
  (Grid.verified4096.1.pullFull 10 0x3e9f4fa7d3e9f4fa7d3e9f4)
private def q307xRead8 : Source := (Grid.page4096.discount.pull 10 0x3ebf5fafd7ebf5fafd7ebf5)
private theorem q307xRead8Ok : q307xRead8.Valid 10 Sample.v :=
  (Grid.verified4096.1.pullFull 10 0x3ebf5fafd7ebf5fafd7ebf5)
private def q307xRead9 : Source := (((Grid.page0.discount.pull 4 0x0).append 4 (Grid.page4096.discount.slice 84 1)).append 5 ((Grid.page10240.discount.slice 84 1).append 1 (Grid.page0.discount.pull 4 0x0)))
private theorem q307xRead9Ok : q307xRead9.Valid 10 Sample.v :=
  (((Grid.verified0.1.pullFull 4 0x0).append (Grid.verified4096.1.slice (i:=84) (m:=1) (by decide +kernel))).append ((Grid.verified10240.1.slice (i:=84) (m:=1) (by decide +kernel)).append (Grid.verified0.1.pullFull 4 0x0)))
private def q307xRead10 : Source := ((((Grid.page17920.discount.append 512 Grid.page24064.discount).append 1024 (Grid.page30208.discount.append 512 Grid.page36352.discount)).append 2048 ((Grid.page42496.discount.append 512 Grid.page48640.discount).append 1024 (Grid.page13824.discount.append 512 Grid.page19968.discount))).append 4096 (Grid.page26112.discount.append 512 Grid.page32256.discount))
private theorem q307xRead10Ok : q307xRead10.Valid 5120 Sample.v := ((((Grid.verified17920.1.append Grid.verified24064.1).append (Grid.verified30208.1.append Grid.verified36352.1)).append ((Grid.verified42496.1.append Grid.verified48640.1).append (Grid.verified13824.1.append Grid.verified19968.1))).append (Grid.verified26112.1.append Grid.verified32256.1))
private def q307xRead11 : Source := (q307xRead10.block 10 0x13a911a90fa90da90b6709670767056703670167)
private theorem q307xRead11Ok : q307xRead11.Valid 10 Sample.v := (q307xRead10Ok.block (m:=10) (code:=0x13a911a90fa90da90b6709670767056703670167) (by decide +kernel))
private def q307xRead12 : Source := ((Grid.aux49152.phi.pull 6 0x130984c2613098).append 6 (Grid.aux65536.phi.pull 4 0x2b158ac56))
private theorem q307xRead12Ok : q307xRead12.Valid 10 Sample.phi :=
  ((Grid.certified49152.phi.short 6 0x130984c2613098 (by decide +kernel)).append (Grid.certified65536.phi.short 4 0x2b158ac56 (by decide +kernel)))
private def q307xRead13 : Source := ((Grid.aux49152.dphi.pull 6 0x130984c2613098).append 6 (Grid.aux65536.dphi.pull 4 0x2b158ac56))
private theorem q307xRead13Ok : q307xRead13.Valid 10 Sample.dphi :=
  ((Grid.certified49152.dphi.short 6 0x130984c2613098 (by decide +kernel)).append (Grid.certified65536.dphi.short 4 0x2b158ac56 (by decide +kernel)))
private def q307xRead14 : Source := ((Grid.aux49152.dphi.pull 6 0x132994ca653299).append 6 (Grid.aux65536.dphi.pull 4 0x2b95cae57))
private theorem q307xRead14Ok : q307xRead14.Valid 10 Sample.dphi :=
  ((Grid.certified49152.dphi.short 6 0x132994ca653299 (by decide +kernel)).append (Grid.certified65536.dphi.short 4 0x2b95cae57 (by decide +kernel)))
private def q307xRead15 : Source := (((Grid.aux62976.phi.append 256 Grid.aux69120.phi).append 512 (Grid.aux75264.phi.append 256 Grid.aux81408.phi)).append 1024 ((Grid.aux81664.phi.append 256 Grid.aux87552.phi).append 512 Grid.aux93696.phi))
private theorem q307xRead15Ok : q307xRead15.Valid 1792 Sample.phi := (((Grid.certified62976.phi.append Grid.certified69120.phi).append (Grid.certified75264.phi.append Grid.certified81408.phi)).append ((Grid.certified81664.phi.append Grid.certified87552.phi).append Grid.certified93696.phi))
private def q307xRead16 : Source := (q307xRead15.block 10 0x60c050c030c020c04ab04ab030c020c010c000c)
private theorem q307xRead16Ok : q307xRead16.Valid 10 Sample.phi := (q307xRead15Ok.block (m:=10) (code:=0x60c050c030c020c04ab04ab030c020c010c000c) (by decide +kernel))
private def q307xRead17 : Source := (((Grid.aux62976.dphi.append 256 Grid.aux69120.dphi).append 512 (Grid.aux75264.dphi.append 256 Grid.aux81408.dphi)).append 1024 ((Grid.aux81664.dphi.append 256 Grid.aux87552.dphi).append 512 Grid.aux93696.dphi))
private theorem q307xRead17Ok : q307xRead17.Valid 1792 Sample.dphi := (((Grid.certified62976.dphi.append Grid.certified69120.dphi).append (Grid.certified75264.dphi.append Grid.certified81408.dphi)).append ((Grid.certified81664.dphi.append Grid.certified87552.dphi).append Grid.certified93696.dphi))
private def q307xRead18 : Source := (q307xRead17.block 10 0x60c050c030c020c04ab04ab030c020c010c000c)
private theorem q307xRead18Ok : q307xRead18.Valid 10 Sample.dphi := (q307xRead17Ok.block (m:=10) (code:=0x60c050c030c020c04ab04ab030c020c010c000c) (by decide +kernel))
private def q307xRead19 : Source := (q307xRead17.block 10 0x60d050d030d020d04ac04ac030d020d010d000d)
private theorem q307xRead19Ok : q307xRead19.Valid 10 Sample.dphi := (q307xRead17Ok.block (m:=10) (code:=0x60d050d030d020d04ac04ac030d020d010d000d) (by decide +kernel))
private def q307xRead20 : Source := ((Grid.aux49152.sinc.pull 6 0x130984c2613098).append 6 (Grid.aux65536.sinc.pull 4 0x2b158ac56))
private theorem q307xRead20Ok : q307xRead20.Valid 10 Sample.sinc :=
  ((Grid.certified49152.sinc.short 6 0x130984c2613098 (by decide +kernel)).append (Grid.certified65536.sinc.short 4 0x2b158ac56 (by decide +kernel)))
private def q307xRead21 : Source := (((Grid.aux62976.sinc.append 256 Grid.aux69120.sinc).append 512 (Grid.aux75264.sinc.append 256 Grid.aux81408.sinc)).append 1024 ((Grid.aux81664.sinc.append 256 Grid.aux87552.sinc).append 512 Grid.aux93696.sinc))
private theorem q307xRead21Ok : q307xRead21.Valid 1792 Sample.sinc := (((Grid.certified62976.sinc.append Grid.certified69120.sinc).append (Grid.certified75264.sinc.append Grid.certified81408.sinc)).append ((Grid.certified81664.sinc.append Grid.certified87552.sinc).append Grid.certified93696.sinc))
private def q307xRead22 : Source := (q307xRead21.block 10 0x60d050d030d020d04ac04ac030d020d010d000d)
private theorem q307xRead22Ok : q307xRead22.Valid 10 Sample.sinc := (q307xRead21Ok.block (m:=10) (code:=0x60d050d030d020d04ac04ac030d020d010d000d) (by decide +kernel))
private def q307xRead23 : Source := ((Grid.aux49152.th.pull 6 0x130984c2613098).append 6 (Grid.aux65536.th.pull 4 0x2b158ac56))
private theorem q307xRead23Ok : q307xRead23.Valid 10 Sample.th :=
  ((Grid.certified49152.th.short 6 0x130984c2613098 (by decide +kernel)).append (Grid.certified65536.th.short 4 0x2b158ac56 (by decide +kernel)))
private def q307xRead24 : Source := (((Grid.aux62976.th.append 256 Grid.aux69120.th).append 512 (Grid.aux75264.th.append 256 Grid.aux81408.th)).append 1024 ((Grid.aux81664.th.append 256 Grid.aux87552.th).append 512 Grid.aux93696.th))
private theorem q307xRead24Ok : q307xRead24.Valid 1792 Sample.th := (((Grid.certified62976.th.append Grid.certified69120.th).append (Grid.certified75264.th.append Grid.certified81408.th)).append ((Grid.certified81664.th.append Grid.certified87552.th).append Grid.certified93696.th))
private def q307xRead25 : Source := (q307xRead24.block 10 0x60d050d030d020d04ac04ac030d020d010d000d)
private theorem q307xRead25Ok : q307xRead25.Valid 10 Sample.th := (q307xRead24Ok.block (m:=10) (code:=0x60d050d030d020d04ac04ac030d020d010d000d) (by decide +kernel))
private def q307xRead26 : Source := (((Grid.page64512.discount.append 512 Grid.page70656.discount).append 1024 (Grid.page76800.discount.append 512 Grid.page82944.discount)).append 2048 (Grid.page89088.discount.append 512 Grid.page95232.discount))
private theorem q307xRead26Ok : q307xRead26.Valid 3072 Sample.v := (((Grid.verified64512.1.append Grid.verified70656.1).append (Grid.verified76800.1.append Grid.verified82944.1)).append (Grid.verified89088.1.append Grid.verified95232.1))
private def q307xRead27 : Source := (q307xRead26.block 10 0xa000800060004000a0008000600040002000000)
private theorem q307xRead27Ok : q307xRead27.Valid 10 Sample.v := (q307xRead26Ok.block (m:=10) (code:=0xa000800060004000a0008000600040002000000) (by decide +kernel))
private def q307xRead28 : Source := (((Grid.page61440.price.append 512 Grid.page67584.price).append 1024 (Grid.page73728.price.append 512 Grid.page79872.price)).append 2048 (Grid.page86016.price.append 512 Grid.page92160.price))
private theorem q307xRead28Ok : q307xRead28.Valid 3072 Sample.U := (((Grid.verified61440.2.append Grid.verified67584.2).append (Grid.verified73728.2.append Grid.verified79872.2)).append (Grid.verified86016.2.append Grid.verified92160.2))
private def q307xRead29 : Source := (q307xRead28.block 10 0xa000800060004000a0008000600040002000000)
private theorem q307xRead29Ok : q307xRead29.Valid 10 Sample.U := (q307xRead28Ok.block (m:=10) (code:=0xa000800060004000a0008000600040002000000) (by decide +kernel))
private def q307xRead30 : Source := (((Grid.page67584.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 (Grid.page92160.price.append 512 Grid.page98304.price))
private theorem q307xRead30Ok : q307xRead30.Valid 3072 Sample.U := (((Grid.verified67584.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append (Grid.verified92160.2.append Grid.verified98304.2))
private def q307xRead31 : Source := (q307xRead30.block 10 0xa010801060104010a0108010601040102010001)
private theorem q307xRead31Ok : q307xRead31.Valid 10 Sample.U := (q307xRead30Ok.block (m:=10) (code:=0xa010801060104010a0108010601040102010001) (by decide +kernel))
private def q307xRead32 : Source := (((Grid.page64512.price.append 512 Grid.page70656.price).append 1024 (Grid.page76800.price.append 512 Grid.page82944.price)).append 2048 (Grid.page89088.price.append 512 Grid.page95232.price))
private theorem q307xRead32Ok : q307xRead32.Valid 3072 Sample.U := (((Grid.verified64512.2.append Grid.verified70656.2).append (Grid.verified76800.2.append Grid.verified82944.2)).append (Grid.verified89088.2.append Grid.verified95232.2))
private def q307xRead33 : Source := (q307xRead32.block 10 0xa000800060004000a0008000600040002000000)
private theorem q307xRead33Ok : q307xRead33.Valid 10 Sample.U := (q307xRead32Ok.block (m:=10) (code:=0xa000800060004000a0008000600040002000000) (by decide +kernel))
private def q307xRead34 : Source := (q307xRead32.block 10 0xa010801060104010a0108010601040102010001)
private theorem q307xRead34Ok : q307xRead34.Valid 10 Sample.U := (q307xRead32Ok.block (m:=10) (code:=0xa010801060104010a0108010601040102010001) (by decide +kernel))
private def q307xRead35 : Source := (Grid.page1024.discount.pull 10 0x14ca6532994ca6532994ca6)
private theorem q307xRead35Ok : q307xRead35.Valid 10 Sample.v :=
  (Grid.verified1024.1.pullFull 10 0x14ca6532994ca6532994ca6)
private def q307xRead36 : Source := (Grid.page0.discount.pull 10 0x2231188c46231188c462311)
private theorem q307xRead36Ok : q307xRead36.Valid 10 Sample.v :=
  (Grid.verified0.1.pullFull 10 0x2231188c46231188c462311)
def q307xInput : Cubes := ⟨⟨⟨packedWord(10,43,288246868826128384,0x3c0000000006000000000090000000000c0000000003c0000000006000000000090000000000c0000000000c00000000000000000000),true⟩,⟨packedWord(10,43,288248518093570048,0x3c0000000006000000000090000000000c0000000003c0000000006000000000090000000000c0000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(10,0,288230469610200104,0x0),true⟩,⟨packedWord(10,0,288230492699944289,0x0),true⟩⟩,⟨⟨packedWord(10,46,288386081601093632,0xbb7c00000002edf00000000bb7c00000002edf00000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(10,48,288437616913678336,0xbb7c00000000bb7c00000000bb7c00000000bb7c00000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(10,0,288231200785432576,0x0),true⟩,⟨packedWord(10,0,288231475663339520,0x0),true⟩⟩⟩
def q307xLeaf : LeafData := ⟨⟨⟨q307xRead2,q307xRead4⟩,⟨⟨packedWord(10,0,288230424738529280,0x0),true⟩,⟨q307xRead5,q307xRead6⟩⟩,⟨⟨packedWord(10,0,288231609881067520,0x0),true⟩,⟨q307xRead7,q307xRead8⟩⟩,⟨packedWord(10,0,288240748902917111,0x0),packedWord(10,0,288243311582626889,0x0)⟩,⟨q307xRead9,q307xRead11⟩,⟨⟨q307xRead12,⟨q307xRead13,q307xRead14⟩⟩,⟨q307xRead16,⟨q307xRead18,q307xRead19⟩⟩⟩,⟨q307xRead20,q307xRead22⟩,⟨q307xRead23,q307xRead25⟩,⟨⟨packedWord(10,10,288231475663339520,0xb3810000000000),packedWord(10,38,288231475663339520,0x6a9db772263474f15b00000000000000000000000000000000000000)⟩,⟨packedWord(10,42,288235275351141863,0x10b74228ff842dd08a3fe10b74228ff842dd08a3fe000000000027aa72fd5c710b74228ff842dd08a3fe10b74228ff842dd08a3fe),packedWord(10,43,288236976952225072,0x2e0eea716075be473cce8bb5c9eee6df95a320cf9de800000000005c2cf5c8af4b850550d7ad704ac559b6edd9585b7f9da0918d6a19)⟩,⟨packedWord(10,31,288230380236805528,0x1115afe9497ee994ee7bbc8341acbd0e83597a1d06b2f43a0d65e8741acbd0f6c0d56b),packedWord(10,31,288230381985148218,0x398a7006f314e00de629c01bcc53803798a7006f314e00d)⟩,⟨packedWord(10,40,288230376151711744,0xf5ac83569d00000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(10,39,288234415337702340,0x366b8a588149dbce4c054b40e2db5600000000024483a24b5489074496a9120e892d52241d125aa4483a24b534051f9775),true⟩⟩⟩,⟨⟨q307xRead27,none⟩,⟨⟨q307xRead29,q307xRead31⟩,⟨q307xRead33,q307xRead34⟩,q307xRead35,q307xRead36,⟨packedWord(10,17,288231475663339561,0x91018c039bc00000091018c039bc828124ff),packedWord(10,19,288231475663339708,0x28701bbc102bc00000028701bbc102bc92375211d)⟩,⟨packedWord(10,26,288233595861708542,0xafe4a76bdbf3bad87ea69683f5afe4a76bdbf3bad87ea69683f58513190000000),packedWord(10,26,288233595863594211,0xafe4b52bdbf71ad87f7a968428afe4b52bdbf71ad87f7a9684288513234000000)⟩,⟨packedWord(10,24,288233595896593405,0xabb681ab466ca972f9a1d35eabb681ab466ca972f9a1d35e823799000000),packedWord(10,24,288233595898479115,0xabb68eab4679a97306a1d36babb68eab4679a97306a1d36b8237a3000000)⟩⟩,⟨⟨packedWord(10,31,288230380236805528,0x1115afe9497ee994ee7bbc8341acbd0e83597a1d06b2f43a0d65e8741acbd0f6c0d56b),packedWord(10,31,288230381985148218,0x398a7006f314e00de629c01bcc53803798a7006f314e00d),packedWord(10,31,288230380956886393,0xb7cc2222fde898c95deb7df7546f4beea8de97dd51bd2fbaa37a5f7546f4bf7f9e4ca),packedWord(10,31,288230380956886394,0xb7cc2222fde898c95deb7df7546f4beea8de97dd51bd2fbaa37a5f7546f4bf7f9e4ca)⟩,⟨packedWord(10,35,288230422198904367,0xb7f9251d314c395949f5760b18bd9aa13f97b35427f314c395949f5760b19cc8fa6df4e8db22d0),packedWord(10,35,288230440748417298,0x24c4e13cec989c279d931384f3b262709e764c4e13cec989c279d),packedWord(10,35,288230424265871502,0x1caf2ef8049d3cc622b748ff97e08f71b7a411ee36f4823dc6de9047b8dbd208f71b7a6341f1f0c),packedWord(10,35,288230424265871503,0x1caf2ef8049d3cc622b748ff97e08f71b7a411ee36f4823dc6de9047b8dbd208f71b7a6341f1f0c)⟩,⟨packedWord(10,21,288231475661321459,0x3d8d57eb781f39bbf50a47d8d57eb781f39bbf50a46fd82e00000),packedWord(10,19,288231475662889233,0x36efd6da94d96d5a1d836efd6da94d96d5a1d82ab3d00000),packedWord(10,20,288231475662386258,0xe89a4e8278e6256dd24ae89a4e8278e6256dd24ab4cd200000),packedWord(10,20,288231475662386259,0xe89a4e8278e6256dd24ae89a4e8278e6256dd24ab4cd200000)⟩,⟨packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0)⟩,⟨packedWord(10,26,288231475602492600,0xe7ebab39d3fece4c7603693416e7fa6679e0d3ce56cf677049c9b226f84000000),packedWord(10,24,288231475652711830,0xa20c3ca1a1799fc51c976bbaa213bda1c387a05da09a17c07dfb7e000000),packedWord(10,25,288231475637718810,0x30cff03859f2dc0a0e6dba12bf0d417185f386c13fce5cc149e5b5342000000),packedWord(10,25,288231475637718811,0x30cff03859f2dc0a0e6dba12bf0d417185f386c13fce5cc149e5b5342000000)⟩⟩,⟨packedWord(10,26,288233595861708542,0xafe4a76bdbf3bad87ea69683f5afe4a76bdbf3bad87ea69683f58513190000000),packedWord(10,24,288233595898479115,0xabb68eab4679a97306a1d36babb68eab4679a97306a1d36b8237a3000000),packedWord(10,25,288233595885978172,0x2b7dd295b09cbaba6d3d1f1146b7dd295b09cbaba6d3d1f11460f1c14000000),packedWord(10,25,288233595885978173,0x2b7dd295b09cbaba6d3d1f1146b7dd295b09cbaba6d3d1f11460f1c14000000)⟩,⟨packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0)⟩,⟨⟨packedWord(10,0,288240748902917111,0x0),packedWord(10,0,288243311582626889,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0)⟩,⟨packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0)⟩,packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q307xLeafValid : q307xLeaf.Valid 10 := ⟨⟨⟨q307xRead2Ok,q307xRead4Ok⟩,⟨q307xRead5Ok,q307xRead6Ok⟩,⟨q307xRead7Ok,q307xRead8Ok⟩,⟨q307xRead9Ok,q307xRead11Ok⟩,⟨⟨q307xRead12Ok,⟨q307xRead13Ok,q307xRead14Ok⟩⟩,⟨q307xRead16Ok,⟨q307xRead18Ok,q307xRead19Ok⟩⟩⟩,⟨q307xRead20Ok,q307xRead22Ok⟩,⟨q307xRead23Ok,q307xRead25Ok⟩⟩,⟨⟨q307xRead27Ok,(by intro t ht; cases ht)⟩,⟨⟨q307xRead29Ok,q307xRead31Ok⟩,⟨q307xRead33Ok,q307xRead34Ok⟩,q307xRead35Ok,q307xRead36Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q307xCheck : Wide.crossing q307xLeaf 10 pMidEight .long q307xInput = true := by decide +kernel
theorem q307xDone  : Solved pMidEight .long 1 10 q307xInput := Wide.crossing_correct q307xLeafValid q307xCheck
end FreeOrder.FullInfo.Packed.GenEightLong
