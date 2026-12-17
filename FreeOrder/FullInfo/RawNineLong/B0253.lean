import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page40
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile61440
import FreeOrder.FullInfo.HighGrid.Tile63488
import FreeOrder.FullInfo.HighGrid.Tile69632
import FreeOrder.FullInfo.HighGrid.Tile75776
import FreeOrder.FullInfo.HighGrid.Tile80896
import FreeOrder.FullInfo.HighGrid.Tile81920
import FreeOrder.FullInfo.HighGrid.Tile88064
import FreeOrder.FullInfo.HighGrid.Tile94208
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page14
import FreeOrder.FullInfo.PriceGrid.Page15
import FreeOrder.FullInfo.PriceGrid.Page17
import FreeOrder.FullInfo.PriceGrid.Page18
import FreeOrder.FullInfo.PriceGrid.Page21
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.PriceGrid.Page27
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
import FreeOrder.FullInfo.MidNinePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenRawNineLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q253xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 (Grid.page92160.discount.append 512 Grid.page61440.discount))
private theorem q253xRead1Ok : q253xRead1.Valid 3072 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append (Grid.verified92160.1.append Grid.verified61440.1))
private def q253xRead2 : Source := (q253xRead1.block 11 0xa000800080006000600040004000200020000000000)
private theorem q253xRead2Ok : q253xRead2.Valid 11 Sample.v := (q253xRead1Ok.block (m:=11) (code:=0xa000800080006000600040004000200020000000000) (by decide +kernel))
private def q253xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 (Grid.page98304.discount.append 512 Grid.page67584.discount))
private theorem q253xRead3Ok : q253xRead3.Valid 3072 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append (Grid.verified98304.1.append Grid.verified67584.1))
private def q253xRead4 : Source := (q253xRead3.block 11 0xa000800080006000600040004000200020000000000)
private theorem q253xRead4Ok : q253xRead4.Valid 11 Sample.v := (q253xRead3Ok.block (m:=11) (code:=0xa000800080006000600040004000200020000000000) (by decide +kernel))
private def q253xRead5 : Source := (Grid.page0.discount.pull 11 0x395cae572b95cae572b95cae5)
private theorem q253xRead5Ok : q253xRead5.Valid 11 Sample.v :=
  (Grid.verified0.1.pullFull 11 0x395cae572b95cae572b95cae5)
private def q253xRead6 : Source := (Grid.page0.discount.pull 11 0x399cce673399cce673399cce6)
private theorem q253xRead6Ok : q253xRead6.Valid 11 Sample.v :=
  (Grid.verified0.1.pullFull 11 0x399cce673399cce673399cce6)
private def q253xRead7 : Source := (Grid.page3584.discount.pull 11 0x6eb75badd6eb75badd6eb75ba)
private theorem q253xRead7Ok : q253xRead7.Valid 11 Sample.v :=
  (Grid.verified3584.1.pullFull 11 0x6eb75badd6eb75badd6eb75ba)
private def q253xRead8 : Source := (Grid.page3584.discount.pull 11 0x6ef77bbddeef77bbddeef77bb)
private theorem q253xRead8Ok : q253xRead8.Valid 11 Sample.v :=
  (Grid.verified3584.1.pullFull 11 0x6ef77bbddeef77bbddeef77bb)
private def q253xRead9 : Source := ((Grid.page0.discount.append 512 Grid.page4608.discount).append 1024 Grid.page10752.discount)
private theorem q253xRead9Ok : q253xRead9.Valid 1536 Sample.v := ((Grid.verified0.1.append Grid.verified4608.1).append Grid.verified10752.1)
private def q253xRead10 : Source := (q253xRead9.block 11 0x4c9000002c9000000000000000000000000)
private theorem q253xRead10Ok : q253xRead10.Valid 11 Sample.v := (q253xRead9Ok.block (m:=11) (code:=0x4c9000002c9000000000000000000000000) (by decide +kernel))
private def q253xRead11 : Source := (((Grid.page32256.discount.append 512 Grid.page38400.discount).append 1024 (Grid.page44544.discount.append 512 Grid.page50688.discount)).append 2048 ((Grid.page30208.discount.append 512 Grid.page56832.discount).append 1024 (Grid.page36352.discount.append 512 Grid.page26112.discount)))
private theorem q253xRead11Ok : q253xRead11.Valid 4096 Sample.v := (((Grid.verified32256.1.append Grid.verified38400.1).append (Grid.verified44544.1.append Grid.verified50688.1)).append ((Grid.verified30208.1.append Grid.verified56832.1).append (Grid.verified36352.1.append Grid.verified26112.1)))
private def q253xRead12 : Source := (q253xRead11.block 11 0xf510dd20b5109d20751055105510351035101510151)
private theorem q253xRead12Ok : q253xRead12.Valid 11 Sample.v := (q253xRead11Ok.block (m:=11) (code:=0xf510dd20b5109d20751055105510351035101510151) (by decide +kernel))
private def q253xRead13 : Source := (Grid.aux40960.phi.append 256 Grid.aux61440.phi)
private theorem q253xRead13Ok : q253xRead13.Valid 512 Sample.phi := (Grid.certified40960.phi.append Grid.certified61440.phi)
private def q253xRead14 : Source := (q253xRead13.block 11 0xae012d00ae012d00ae00ae00ae00ae00ae00ae00ae)
private theorem q253xRead14Ok : q253xRead14.Valid 11 Sample.phi := (q253xRead13Ok.block (m:=11) (code:=0xae012d00ae012d00ae00ae00ae00ae00ae00ae00ae) (by decide +kernel))
private def q253xRead15 : Source := (Grid.aux40960.dphi.append 256 Grid.aux61440.dphi)
private theorem q253xRead15Ok : q253xRead15.Valid 512 Sample.dphi := (Grid.certified40960.dphi.append Grid.certified61440.dphi)
private def q253xRead16 : Source := (q253xRead15.block 11 0xae012d00ae012d00ae00ae00ae00ae00ae00ae00ae)
private theorem q253xRead16Ok : q253xRead16.Valid 11 Sample.dphi := (q253xRead15Ok.block (m:=11) (code:=0xae012d00ae012d00ae00ae00ae00ae00ae00ae00ae) (by decide +kernel))
private def q253xRead17 : Source := (q253xRead15.block 11 0xaf012e00af012e00af00af00af00af00af00af00af)
private theorem q253xRead17Ok : q253xRead17.Valid 11 Sample.dphi := (q253xRead15Ok.block (m:=11) (code:=0xaf012e00af012e00af00af00af00af00af00af00af) (by decide +kernel))
private def q253xRead18 : Source := (((Grid.aux69632.phi.append 256 Grid.aux75776.phi).append 512 (Grid.aux81920.phi.append 256 Grid.aux81152.phi)).append 1024 ((Grid.aux88064.phi.append 256 Grid.aux94208.phi).append 512 Grid.aux63488.phi))
private theorem q253xRead18Ok : q253xRead18.Valid 1792 Sample.phi := (((Grid.certified69632.phi.append Grid.certified75776.phi).append (Grid.certified81920.phi.append Grid.certified81152.phi)).append ((Grid.certified88064.phi.append Grid.certified94208.phi).append Grid.certified63488.phi))
private def q253xRead19 : Source := (q253xRead18.block 11 0x6460546033604460336024602460146014600460046)
private theorem q253xRead19Ok : q253xRead19.Valid 11 Sample.phi := (q253xRead18Ok.block (m:=11) (code:=0x6460546033604460336024602460146014600460046) (by decide +kernel))
private def q253xRead20 : Source := (((Grid.aux69632.dphi.append 256 Grid.aux75776.dphi).append 512 (Grid.aux81920.dphi.append 256 Grid.aux81152.dphi)).append 1024 ((Grid.aux88064.dphi.append 256 Grid.aux94208.dphi).append 512 Grid.aux63488.dphi))
private theorem q253xRead20Ok : q253xRead20.Valid 1792 Sample.dphi := (((Grid.certified69632.dphi.append Grid.certified75776.dphi).append (Grid.certified81920.dphi.append Grid.certified81152.dphi)).append ((Grid.certified88064.dphi.append Grid.certified94208.dphi).append Grid.certified63488.dphi))
private def q253xRead21 : Source := (q253xRead20.block 11 0x6460546033604460336024602460146014600460046)
private theorem q253xRead21Ok : q253xRead21.Valid 11 Sample.dphi := (q253xRead20Ok.block (m:=11) (code:=0x6460546033604460336024602460146014600460046) (by decide +kernel))
private def q253xRead22 : Source := (q253xRead20.block 11 0x6470547033704470337024702470147014700470047)
private theorem q253xRead22Ok : q253xRead22.Valid 11 Sample.dphi := (q253xRead20Ok.block (m:=11) (code:=0x6470547033704470337024702470147014700470047) (by decide +kernel))
private def q253xRead23 : Source := (Grid.aux40960.sinc.append 256 Grid.aux61440.sinc)
private theorem q253xRead23Ok : q253xRead23.Valid 512 Sample.sinc := (Grid.certified40960.sinc.append Grid.certified61440.sinc)
private def q253xRead24 : Source := (q253xRead23.block 11 0xae012d00ae012d00ae00ae00ae00ae00ae00ae00ae)
private theorem q253xRead24Ok : q253xRead24.Valid 11 Sample.sinc := (q253xRead23Ok.block (m:=11) (code:=0xae012d00ae012d00ae00ae00ae00ae00ae00ae00ae) (by decide +kernel))
private def q253xRead25 : Source := (((Grid.aux69632.sinc.append 256 Grid.aux75776.sinc).append 512 (Grid.aux81920.sinc.append 256 Grid.aux81152.sinc)).append 1024 ((Grid.aux88064.sinc.append 256 Grid.aux94208.sinc).append 512 Grid.aux63488.sinc))
private theorem q253xRead25Ok : q253xRead25.Valid 1792 Sample.sinc := (((Grid.certified69632.sinc.append Grid.certified75776.sinc).append (Grid.certified81920.sinc.append Grid.certified81152.sinc)).append ((Grid.certified88064.sinc.append Grid.certified94208.sinc).append Grid.certified63488.sinc))
private def q253xRead26 : Source := (q253xRead25.block 11 0x6470547033704470337024702470147014700470047)
private theorem q253xRead26Ok : q253xRead26.Valid 11 Sample.sinc := (q253xRead25Ok.block (m:=11) (code:=0x6470547033704470337024702470147014700470047) (by decide +kernel))
private def q253xRead27 : Source := (Grid.aux40960.th.append 256 Grid.aux61440.th)
private theorem q253xRead27Ok : q253xRead27.Valid 512 Sample.th := (Grid.certified40960.th.append Grid.certified61440.th)
private def q253xRead28 : Source := (q253xRead27.block 11 0xae012d00ae012d00ae00ae00ae00ae00ae00ae00ae)
private theorem q253xRead28Ok : q253xRead28.Valid 11 Sample.th := (q253xRead27Ok.block (m:=11) (code:=0xae012d00ae012d00ae00ae00ae00ae00ae00ae00ae) (by decide +kernel))
private def q253xRead29 : Source := (((Grid.aux69632.th.append 256 Grid.aux75776.th).append 512 (Grid.aux81920.th.append 256 Grid.aux81152.th)).append 1024 ((Grid.aux88064.th.append 256 Grid.aux94208.th).append 512 Grid.aux63488.th))
private theorem q253xRead29Ok : q253xRead29.Valid 1792 Sample.th := (((Grid.certified69632.th.append Grid.certified75776.th).append (Grid.certified81920.th.append Grid.certified81152.th)).append ((Grid.certified88064.th.append Grid.certified94208.th).append Grid.certified63488.th))
private def q253xRead30 : Source := (q253xRead29.block 11 0x6470547033704470337024702470147014700470047)
private theorem q253xRead30Ok : q253xRead30.Valid 11 Sample.th := (q253xRead29Ok.block (m:=11) (code:=0x6470547033704470337024702470147014700470047) (by decide +kernel))
private def q253xRead31 : Source := (((Grid.page70656.discount.append 512 Grid.page76800.discount).append 1024 (Grid.page82944.discount.append 512 Grid.page89088.discount)).append 2048 (Grid.page95232.discount.append 512 Grid.page64512.discount))
private theorem q253xRead31Ok : q253xRead31.Valid 3072 Sample.v := (((Grid.verified70656.1.append Grid.verified76800.1).append (Grid.verified82944.1.append Grid.verified89088.1)).append (Grid.verified95232.1.append Grid.verified64512.1))
private def q253xRead32 : Source := (q253xRead31.block 11 0xa000800080006000600040004000200020000000000)
private theorem q253xRead32Ok : q253xRead32.Valid 11 Sample.v := (q253xRead31Ok.block (m:=11) (code:=0xa000800080006000600040004000200020000000000) (by decide +kernel))
private def q253xRead33 : Source := (((Grid.page67584.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 (Grid.page92160.price.append 512 Grid.page61440.price))
private theorem q253xRead33Ok : q253xRead33.Valid 3072 Sample.U := (((Grid.verified67584.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append (Grid.verified92160.2.append Grid.verified61440.2))
private def q253xRead34 : Source := (q253xRead33.block 11 0xa000800080006000600040004000200020000000000)
private theorem q253xRead34Ok : q253xRead34.Valid 11 Sample.U := (q253xRead33Ok.block (m:=11) (code:=0xa000800080006000600040004000200020000000000) (by decide +kernel))
private def q253xRead35 : Source := (((Grid.page73728.price.append 512 Grid.page79872.price).append 1024 (Grid.page86016.price.append 512 Grid.page92160.price)).append 2048 (Grid.page98304.price.append 512 Grid.page67584.price))
private theorem q253xRead35Ok : q253xRead35.Valid 3072 Sample.U := (((Grid.verified73728.2.append Grid.verified79872.2).append (Grid.verified86016.2.append Grid.verified92160.2)).append (Grid.verified98304.2.append Grid.verified67584.2))
private def q253xRead36 : Source := (q253xRead35.block 11 0xa010801080106010601040104010201020100010001)
private theorem q253xRead36Ok : q253xRead36.Valid 11 Sample.U := (q253xRead35Ok.block (m:=11) (code:=0xa010801080106010601040104010201020100010001) (by decide +kernel))
private def q253xRead37 : Source := (((Grid.page70656.price.append 512 Grid.page76800.price).append 1024 (Grid.page82944.price.append 512 Grid.page89088.price)).append 2048 (Grid.page95232.price.append 512 Grid.page64512.price))
private theorem q253xRead37Ok : q253xRead37.Valid 3072 Sample.U := (((Grid.verified70656.2.append Grid.verified76800.2).append (Grid.verified82944.2.append Grid.verified89088.2)).append (Grid.verified95232.2.append Grid.verified64512.2))
private def q253xRead38 : Source := (q253xRead37.block 11 0xa000800080006000600040004000200020000000000)
private theorem q253xRead38Ok : q253xRead38.Valid 11 Sample.U := (q253xRead37Ok.block (m:=11) (code:=0xa000800080006000600040004000200020000000000) (by decide +kernel))
private def q253xRead39 : Source := (q253xRead37.block 11 0xa010801080106010601040104010201020100010001)
private theorem q253xRead39Ok : q253xRead39.Valid 11 Sample.U := (q253xRead37Ok.block (m:=11) (code:=0xa010801080106010601040104010201020100010001) (by decide +kernel))
private def q253xRead40 : Source := (Grid.page0.discount.append 512 Grid.page512.discount)
private theorem q253xRead40Ok : q253xRead40.Valid 1024 Sample.v := (Grid.verified0.1.append Grid.verified512.1)
private def q253xRead41 : Source := (q253xRead40.block 11 0x2f602f602f602f602f602f6017402f6017402f60174)
private theorem q253xRead41Ok : q253xRead41.Valid 11 Sample.v := (q253xRead40Ok.block (m:=11) (code:=0x2f602f602f602f602f602f6017402f6017402f60174) (by decide +kernel))
private def q253xRead42 : Source := (Grid.page0.discount.pull 11 0x1400920102cce0033800ce01)
private theorem q253xRead42Ok : q253xRead42.Valid 11 Sample.v :=
  (Grid.verified0.1.pullFull 11 0x1400920102cce0033800ce01)
def q253xInput : Cubes := ⟨⟨⟨packedWord(11,43,288246868826128384,0x3c00000000078000000000c00000000018000000000240000000004800000000060000000000c0000000000c00000000018000000000),true⟩,⟨packedWord(11,43,288248518093570048,0x3c00000000078000000000c00000000018000000000240000000004800000000060000000000c0000000000c00000000018000000000),true⟩⟩,⟨⟨packedWord(11,0,288230492699944288,0x0),true⟩,⟨packedWord(11,0,288230530083339633,0x0),true⟩⟩,⟨⟨packedWord(11,46,288334546288508928,0xbb7c0000000000000000000bb7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(11,46,288386081601093632,0x2edf00000000bb7c0000000000000000000bb7c0000000000000000000bb7c00000002edf00000000bb7c00000002edf00000000bb7c00000002edf00000000),true⟩⟩,⟨⟨packedWord(11,39,288230376151711744,0x20000000000000000000800000000000000000020000000000000000000),true⟩,⟨packedWord(11,39,288230651029618688,0x100000000020000000004000000000800000000100000000020000000000000000000800000000000000000020000000000000000000),true⟩⟩⟩
def q253xLeaf : LeafData := ⟨⟨⟨q253xRead2,q253xRead4⟩,⟨⟨packedWord(11,0,288230437623431168,0x0),true⟩,⟨q253xRead5,q253xRead6⟩⟩,⟨⟨packedWord(11,0,288231456872857600,0x0),true⟩,⟨q253xRead7,q253xRead8⟩⟩,⟨packedWord(11,0,288238229806195839,0x0),packedWord(11,0,288240748902917201,0x0)⟩,⟨q253xRead10,q253xRead12⟩,⟨⟨q253xRead14,⟨q253xRead16,q253xRead17⟩⟩,⟨q253xRead19,⟨q253xRead21,q253xRead22⟩⟩⟩,⟨q253xRead24,q253xRead26⟩,⟨q253xRead28,q253xRead30⟩,⟨⟨packedWord(11,5,288231475663339520,0x400000000),packedWord(11,37,288231475663339520,0x1393327420000000006c28a58a2c0000000000000000000000000000000000000000000000000000000)⟩,⟨packedWord(11,40,288233384554995537,0xd5d65572e2d5d65572e2b1c8ddf935d5d65572e20000000000d5d65572e2d5d65572e2d5d65572e2d5d65572e2d5d65572e2d5d65572e2),packedWord(11,43,288235577599135342,0x12c104cbe2e259de4b8b2d01cde736950965605cae600000000000259ff7975a04b3fef2eb40967b2ddb26d2cf65bb64da5998ad59c54b3315ab38a)⟩,⟨packedWord(11,31,288230381985148217,0x18ff3e07400000007314e00d00000001cc53803400000000000000036ea08be6dd4117de43521b3c86a436),packedWord(11,32,288230383915896135,0xe4f2cac300000000e4f2cac300000000e4f2cac3e4f2cac3e4f2cac3e4f2cac3e4f2cac3e4f2cac3e4f2cac3)⟩,⟨packedWord(11,40,288230376151711744,0xf2a135d1430000000000fe83b1dee0000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(11,40,288234272275594043,0x46380d2074000000000036261afc58000000000036261afc58c9e14cfec6c9e14cfec6a08687a66fa08687a66f745e63e101745e63e101),true⟩⟩⟩,⟨⟨q253xRead32,none⟩,⟨⟨q253xRead34,q253xRead36⟩,⟨q253xRead38,q253xRead39⟩,q253xRead41,q253xRead42,⟨packedWord(11,17,288231475663339561,0x493fc00000000004880244063003180737839bc82804140),packedWord(11,19,288231475663339708,0x1484740000000000050e00a1c06ef00dde0815e102bc92371246e)⟩,⟨packedWord(11,26,288233595861708542,0xafe4a76bf929daf6fceebdbf3bad87ea6b61fa9a5a0fd69683f58513192144c64),packedWord(11,26,288233595863594211,0xafe4b52bf92d4af6fdc6bdbf71ad87f7ab61fdea5a10a29684288513236144c8d)⟩,⟨packedWord(11,24,288233595896593405,0xabb681abb681ab466cab466ca972f9a972f9a1d35ea1d35e823799823799),packedWord(11,24,288233595898479115,0xabb68eabb68eab4679ab4679a97306a97306a1d36ba1d36b8237a38237a3)⟩⟩,⟨⟨packedWord(11,31,288230381985148217,0x18ff3e07400000007314e00d00000001cc53803400000000000000036ea08be6dd4117de43521b3c86a436),packedWord(11,32,288230383915896135,0xe4f2cac300000000e4f2cac300000000e4f2cac3e4f2cac3e4f2cac3e4f2cac3e4f2cac3e4f2cac3e4f2cac3),packedWord(11,32,288230382813447184,0x92810774000000009d7bf2c1000000009d7bf2c141b6093641b609365967c7d55967c7d5745f4454745f4454),packedWord(11,32,288230382813447185,0x92810774000000009d7bf2c1000000009d7bf2c141b6093641b609365967c7d55967c7d5745f4454745f4454)⟩,⟨packedWord(11,35,288230421932097083,0x135c2eaa98000000001a22221db16b8dbdce68888876cc2c01655185802caa4ea4ee05c9d49dc0b9c65b1b56b8cb636ad),packedWord(11,35,288230444823942790,0x1cc6724cdc000000007319c9337000000001cc6724cdf98ce499bf319c9337e6339266fcc6724cdf98ce499bf319c9337),packedWord(11,35,288230427769538387,0x1a3d07265c00000000475b5011d0000000011d6d40474f0c191081e183221051aa48c12a35491825a7da168634fb42d0c),packedWord(11,35,288230427769538388,0x1a3d07265c00000000475b5011d0000000011d6d40474f0c191081e183221051aa48c12a35491825a7da168634fb42d0c)⟩,⟨packedWord(11,21,288231475661321459,0x3d8d57ec6abf5bc0fade07ce6efe7377ea148f50a46fd82f7ec17),packedWord(11,19,288231475662889233,0x36efd6ddfadb529b6a5365b56cb6ad0ec1a1d82ab3d5567a),packedWord(11,20,288231475662386258,0xe89a4e89a4e8278e8278e6256e6256dd24add24ab4cd2b4cd2),packedWord(11,20,288231475662386259,0xe89a4e89a4e8278e8278e6256e6256dd24add24ab4cd2b4cd2)⟩,⟨packedWord(11,0,288230376151711744,0x0),packedWord(11,0,288230376151711744,0x0),packedWord(11,0,288230376151711744,0x0),packedWord(11,0,288230376151711744,0x0)⟩,⟨packedWord(11,26,288231475614105119,0xbbae0caeeda6fbb36f56ed7487b9209cae48272b0a7b06c29ec18ddab82376ae0),packedWord(11,23,288231475656229355,0x3633b46c6eead82e65b0e5035a4e76b49cece2ee59c5dcaa247fd448ff),packedWord(11,25,288231475644184862,0x247ed69240b9391a4c148e45de40ee2b2077158a0230c501185be7782df3bc1),packedWord(11,25,288231475644184863,0x247ed69240b9391a4c148e45de40ee2b2077158a0230c501185be7782df3bc1)⟩⟩,⟨packedWord(11,26,288233595861708542,0xafe4a76bf929daf6fceebdbf3bad87ea6b61fa9a5a0fd69683f58513192144c64),packedWord(11,24,288233595898479115,0xabb68eabb68eab4679ab4679a97306a97306a1d36ba1d36b8237a38237a3),packedWord(11,25,288233595885978172,0x2b7dd295bee94ad84e5d6c272eae9b4f574da7a3e228d1f11460f1c15078e0a),packedWord(11,25,288233595885978173,0x2b7dd295bee94ad84e5d6c272eae9b4f574da7a3e228d1f11460f1c15078e0a)⟩,⟨packedWord(11,0,288230376151711744,0x0),packedWord(11,0,288230376151711744,0x0),packedWord(11,0,288230376151711744,0x0),packedWord(11,0,288230376151711744,0x0)⟩,⟨⟨packedWord(11,0,288230376151711744,0x0),packedWord(11,0,288230376151711744,0x0),packedWord(11,0,288230376151711744,0x0),packedWord(11,0,288230376151711744,0x0)⟩,⟨packedWord(11,0,288230376151711744,0x0),packedWord(11,0,288230376151711744,0x0),packedWord(11,0,288230376151711744,0x0),packedWord(11,0,288230376151711744,0x0)⟩,packedWord(11,0,288230376151711744,0x0),packedWord(11,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q253xLeafValid : q253xLeaf.Valid 11 := ⟨⟨⟨q253xRead2Ok,q253xRead4Ok⟩,⟨q253xRead5Ok,q253xRead6Ok⟩,⟨q253xRead7Ok,q253xRead8Ok⟩,⟨q253xRead10Ok,q253xRead12Ok⟩,⟨⟨q253xRead14Ok,⟨q253xRead16Ok,q253xRead17Ok⟩⟩,⟨q253xRead19Ok,⟨q253xRead21Ok,q253xRead22Ok⟩⟩⟩,⟨q253xRead24Ok,q253xRead26Ok⟩,⟨q253xRead28Ok,q253xRead30Ok⟩⟩,⟨⟨q253xRead32Ok,(by intro t ht; cases ht)⟩,⟨⟨q253xRead34Ok,q253xRead36Ok⟩,⟨q253xRead38Ok,q253xRead39Ok⟩,q253xRead41Ok,q253xRead42Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q253xCheck : Wide.tiny q253xLeaf 11 pMidNine .long q253xInput = true := by decide +kernel
theorem q253xDone  : Solved pMidNine .long 1 11 q253xInput := Wide.tiny_correct q253xLeafValid q253xCheck
end FreeOrder.FullInfo.Packed.GenRawNineLong
