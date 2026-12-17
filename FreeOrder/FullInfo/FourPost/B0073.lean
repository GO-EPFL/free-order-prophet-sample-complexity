import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page40
import FreeOrder.FullInfo.AuxGrid.Page45
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile55296
import FreeOrder.FullInfo.HighGrid.Tile64512
import FreeOrder.FullInfo.HighGrid.Tile67072
import FreeOrder.FullInfo.HighGrid.Tile69120
import FreeOrder.FullInfo.HighGrid.Tile72704
import FreeOrder.FullInfo.HighGrid.Tile73216
import FreeOrder.FullInfo.HighGrid.Tile78848
import FreeOrder.FullInfo.HighGrid.Tile79360
import FreeOrder.FullInfo.HighGrid.Tile82944
import FreeOrder.FullInfo.HighGrid.Tile85504
import FreeOrder.FullInfo.HighGrid.Tile91648
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page13
import FreeOrder.FullInfo.PriceGrid.Page14
import FreeOrder.FullInfo.PriceGrid.Page15
import FreeOrder.FullInfo.PriceGrid.Page16
import FreeOrder.FullInfo.PriceGrid.Page17
import FreeOrder.FullInfo.PriceGrid.Page18
import FreeOrder.FullInfo.PriceGrid.Page19
import FreeOrder.FullInfo.PriceGrid.Page20
import FreeOrder.FullInfo.PriceGrid.Page21
import FreeOrder.FullInfo.PriceGrid.Page22
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.PriceGrid.Page25
import FreeOrder.FullInfo.PriceGrid.Page27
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
import FreeOrder.FullInfo.MiddleFour
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFourPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q73xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q73xRead1Ok : q73xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q73xRead2 : Source := (q73xRead1.block 18 0x8000600040002000800080006000600040004000200020008000600040002000000)
private theorem q73xRead2Ok : q73xRead2.Valid 18 Sample.v := (q73xRead1Ok.block (m:=18) (code:=0x8000600040002000800080006000600040004000200020008000600040002000000) (by decide +kernel))
private def q73xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q73xRead3Ok : q73xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q73xRead4 : Source := (q73xRead3.block 18 0x8000600040002000800080006000600040004000200020008000600040002000000)
private theorem q73xRead4Ok : q73xRead4.Valid 18 Sample.v := (q73xRead3Ok.block (m:=18) (code:=0x8000600040002000800080006000600040004000200020008000600040002000000) (by decide +kernel))
private def q73xRead5 : Source := (Grid.page0.discount.pull 18 0x7c3e1f0f87c4b1f12c7c4b1f12c7c4b2592c964b)
private theorem q73xRead5Ok : q73xRead5.Valid 18 Sample.v :=
  (Grid.verified0.1.pullFull 18 0x7c3e1f0f87c4b1f12c7c4b1f12c7c4b2592c964b)
private def q73xRead6 : Source := (Grid.page0.discount.pull 18 0x7e3f1f8fc7e4c1f9307e4c1f9307e4c26130984c)
private theorem q73xRead6Ok : q73xRead6.Valid 18 Sample.v :=
  (Grid.verified0.1.pullFull 18 0x7e3f1f8fc7e4c1f9307e4c1f9307e4c26130984c)
private def q73xRead7 : Source := (Grid.page6144.discount.append 512 Grid.page6656.discount)
private theorem q73xRead7Ok : q73xRead7.Valid 1024 Sample.v := (Grid.verified6144.1.append Grid.verified6656.1)
private def q73xRead8 : Source := (q73xRead7.block 18 0x15c015c015c015c015c015c0298015c0298015c0298015c0298015c015c015c015c015c)
private theorem q73xRead8Ok : q73xRead8.Valid 18 Sample.v := (q73xRead7Ok.block (m:=18) (code:=0x15c015c015c015c015c015c0298015c0298015c0298015c0298015c015c015c015c015c) (by decide +kernel))
private def q73xRead9 : Source := (q73xRead7.block 18 0x15d015d015d015d015d015d0299015d0299015d0299015d0299015d015d015d015d015d)
private theorem q73xRead9Ok : q73xRead9.Valid 18 Sample.v := (q73xRead7Ok.block (m:=18) (code:=0x15d015d015d015d015d015d0299015d0299015d0299015d0299015d015d015d015d015d) (by decide +kernel))
private def q73xRead10 : Source := (((Grid.page2560.discount.append 512 Grid.page8704.discount).append 1024 (Grid.page14848.discount.append 512 Grid.page20992.discount)).append 2048 ((Grid.page27136.discount.append 512 Grid.page512.discount).append 1024 Grid.page0.discount))
private theorem q73xRead10Ok : q73xRead10.Valid 3584 Sample.v := (((Grid.verified2560.1.append Grid.verified8704.1).append (Grid.verified14848.1.append Grid.verified20992.1)).append ((Grid.verified27136.1.append Grid.verified512.1).append Grid.verified0.1))
private def q73xRead11 : Source := (q73xRead10.block 18 0xd5c0d5c0d5c0d5c0d5c0d5c03730d5c01730d5c0a980d5c0a9809590759055903590159)
private theorem q73xRead11Ok : q73xRead11.Valid 18 Sample.v := (q73xRead10Ok.block (m:=18) (code:=0xd5c0d5c0d5c0d5c0d5c0d5c03730d5c01730d5c0a980d5c0a9809590759055903590159) (by decide +kernel))
private def q73xRead12 : Source := ((((Grid.page31744.discount.append 512 Grid.page37888.discount).append 1024 (Grid.page44032.discount.append 512 Grid.page50176.discount)).append 2048 ((Grid.page56320.discount.append 512 Grid.page33280.discount).append 1024 (Grid.page24064.discount.append 512 Grid.page39424.discount))).append 4096 (((Grid.page30208.discount.append 512 Grid.page45568.discount).append 1024 (Grid.page36352.discount.append 512 Grid.page51712.discount)).append 2048 ((Grid.page42496.discount.append 512 Grid.page10240.discount).append 1024 (Grid.page16384.discount.append 512 Grid.page22528.discount))))
private theorem q73xRead12Ok : q73xRead12.Valid 8192 Sample.v := ((((Grid.verified31744.1.append Grid.verified37888.1).append (Grid.verified44032.1.append Grid.verified50176.1)).append ((Grid.verified56320.1.append Grid.verified33280.1).append (Grid.verified24064.1.append Grid.verified39424.1))).append (((Grid.verified30208.1.append Grid.verified45568.1).append (Grid.verified36352.1.append Grid.verified51712.1)).append ((Grid.verified42496.1.append Grid.verified10240.1).append (Grid.verified16384.1.append Grid.verified22528.1))))
private def q73xRead13 : Source := (Grid.page28672.discount.append 512 Grid.page27136.discount)
private theorem q73xRead13Ok : q73xRead13.Valid 1024 Sample.v := (Grid.verified28672.1.append Grid.verified27136.1)
private def q73xRead14 : Source := ((q73xRead12.block 16 0x1f8a1d8a1b8a197117881571138811710f880d710b88096f076f056f036f016f).append 16 (q73xRead13.block 2 0x388018a))
private theorem q73xRead14Ok : q73xRead14.Valid 18 Sample.v := ((q73xRead12Ok.block (m:=16) (code:=0x1f8a1d8a1b8a197117881571138811710f880d710b88096f076f056f036f016f) (by decide +kernel)).append (q73xRead13Ok.block (m:=2) (code:=0x388018a) (by decide +kernel)))
private def q73xRead15 : Source := ((Grid.aux41472.phi.append 256 Grid.aux46080.phi).append 512 (Grid.aux55296.phi.append 256 Grid.aux69120.phi))
private theorem q73xRead15Ok : q73xRead15.Valid 1024 Sample.phi := ((Grid.certified41472.phi.append Grid.certified46080.phi).append (Grid.certified55296.phi.append Grid.certified69120.phi))
private def q73xRead16 : Source := (q73xRead15.block 18 0x1770375037503750375028e0177028e0177028e0177028e017700900090009000900090)
private theorem q73xRead16Ok : q73xRead16.Valid 18 Sample.phi := (q73xRead15Ok.block (m:=18) (code:=0x1770375037503750375028e0177028e0177028e0177028e017700900090009000900090) (by decide +kernel))
private def q73xRead17 : Source := ((Grid.aux41472.dphi.append 256 Grid.aux46080.dphi).append 512 (Grid.aux55296.dphi.append 256 Grid.aux69120.dphi))
private theorem q73xRead17Ok : q73xRead17.Valid 1024 Sample.dphi := ((Grid.certified41472.dphi.append Grid.certified46080.dphi).append (Grid.certified55296.dphi.append Grid.certified69120.dphi))
private def q73xRead18 : Source := (q73xRead17.block 18 0x1770375037503750375028e0177028e0177028e0177028e017700900090009000900090)
private theorem q73xRead18Ok : q73xRead18.Valid 18 Sample.dphi := (q73xRead17Ok.block (m:=18) (code:=0x1770375037503750375028e0177028e0177028e0177028e017700900090009000900090) (by decide +kernel))
private def q73xRead19 : Source := (q73xRead17.block 18 0x1780376037603760376028f0178028f0178028f0178028f017800910091009100910091)
private theorem q73xRead19Ok : q73xRead19.Valid 18 Sample.dphi := (q73xRead17Ok.block (m:=18) (code:=0x1780376037603760376028f0178028f0178028f0178028f017800910091009100910091) (by decide +kernel))
private def q73xRead20 : Source := ((((Grid.aux64512.phi.append 256 Grid.aux72960.phi).append 512 (Grid.aux73216.phi.append 256 Grid.aux79104.phi)).append 1024 ((Grid.aux79360.phi.append 256 Grid.aux82944.phi).append 512 (Grid.aux85504.phi.append 256 Grid.aux91648.phi))).append 2048 Grid.aux67072.phi)
private theorem q73xRead20Ok : q73xRead20.Valid 2304 Sample.phi := ((((Grid.certified64512.phi.append Grid.certified72960.phi).append (Grid.certified73216.phi.append Grid.certified79104.phi)).append ((Grid.certified79360.phi.append Grid.certified82944.phi).append (Grid.certified85504.phi.append Grid.certified91648.phi))).append Grid.certified67072.phi)
private def q73xRead21 : Source := (q73xRead20.block 18 0x8a407a406a404a402a407a4058c06a4058c04a4036802a4016800a600a600a600a600a6)
private theorem q73xRead21Ok : q73xRead21.Valid 18 Sample.phi := (q73xRead20Ok.block (m:=18) (code:=0x8a407a406a404a402a407a4058c06a4058c04a4036802a4016800a600a600a600a600a6) (by decide +kernel))
private def q73xRead22 : Source := ((((Grid.aux64512.dphi.append 256 Grid.aux72960.dphi).append 512 (Grid.aux73216.dphi.append 256 Grid.aux79104.dphi)).append 1024 ((Grid.aux79360.dphi.append 256 Grid.aux82944.dphi).append 512 (Grid.aux85504.dphi.append 256 Grid.aux91648.dphi))).append 2048 Grid.aux67072.dphi)
private theorem q73xRead22Ok : q73xRead22.Valid 2304 Sample.dphi := ((((Grid.certified64512.dphi.append Grid.certified72960.dphi).append (Grid.certified73216.dphi.append Grid.certified79104.dphi)).append ((Grid.certified79360.dphi.append Grid.certified82944.dphi).append (Grid.certified85504.dphi.append Grid.certified91648.dphi))).append Grid.certified67072.dphi)
private def q73xRead23 : Source := (q73xRead22.block 18 0x8a407a406a404a402a407a4058c06a4058c04a4036802a4016800a600a600a600a600a6)
private theorem q73xRead23Ok : q73xRead23.Valid 18 Sample.dphi := (q73xRead22Ok.block (m:=18) (code:=0x8a407a406a404a402a407a4058c06a4058c04a4036802a4016800a600a600a600a600a6) (by decide +kernel))
private def q73xRead24 : Source := (q73xRead22.block 18 0x8a507a506a504a502a507a5058d06a5058d04a5036902a5016900a700a700a700a700a7)
private theorem q73xRead24Ok : q73xRead24.Valid 18 Sample.dphi := (q73xRead22Ok.block (m:=18) (code:=0x8a507a506a504a502a507a5058d06a5058d04a5036902a5016900a700a700a700a700a7) (by decide +kernel))
private def q73xRead25 : Source := ((Grid.aux41472.sinc.append 256 Grid.aux46080.sinc).append 512 (Grid.aux55296.sinc.append 256 Grid.aux69120.sinc))
private theorem q73xRead25Ok : q73xRead25.Valid 1024 Sample.sinc := ((Grid.certified41472.sinc.append Grid.certified46080.sinc).append (Grid.certified55296.sinc.append Grid.certified69120.sinc))
private def q73xRead26 : Source := (q73xRead25.block 18 0x1770375037503750375028e0177028e0177028e0177028e017700900090009000900090)
private theorem q73xRead26Ok : q73xRead26.Valid 18 Sample.sinc := (q73xRead25Ok.block (m:=18) (code:=0x1770375037503750375028e0177028e0177028e0177028e017700900090009000900090) (by decide +kernel))
private def q73xRead27 : Source := ((((Grid.aux64512.sinc.append 256 Grid.aux72960.sinc).append 512 (Grid.aux73216.sinc.append 256 Grid.aux79104.sinc)).append 1024 ((Grid.aux79360.sinc.append 256 Grid.aux82944.sinc).append 512 (Grid.aux85504.sinc.append 256 Grid.aux91648.sinc))).append 2048 Grid.aux67072.sinc)
private theorem q73xRead27Ok : q73xRead27.Valid 2304 Sample.sinc := ((((Grid.certified64512.sinc.append Grid.certified72960.sinc).append (Grid.certified73216.sinc.append Grid.certified79104.sinc)).append ((Grid.certified79360.sinc.append Grid.certified82944.sinc).append (Grid.certified85504.sinc.append Grid.certified91648.sinc))).append Grid.certified67072.sinc)
private def q73xRead28 : Source := (q73xRead27.block 18 0x8a507a506a504a502a507a5058d06a5058d04a5036902a5016900a700a700a700a700a7)
private theorem q73xRead28Ok : q73xRead28.Valid 18 Sample.sinc := (q73xRead27Ok.block (m:=18) (code:=0x8a507a506a504a502a507a5058d06a5058d04a5036902a5016900a700a700a700a700a7) (by decide +kernel))
private def q73xRead29 : Source := ((Grid.aux41472.th.append 256 Grid.aux46080.th).append 512 (Grid.aux55296.th.append 256 Grid.aux69120.th))
private theorem q73xRead29Ok : q73xRead29.Valid 1024 Sample.th := ((Grid.certified41472.th.append Grid.certified46080.th).append (Grid.certified55296.th.append Grid.certified69120.th))
private def q73xRead30 : Source := (q73xRead29.block 18 0x1770375037503750375028e0177028e0177028e0177028e017700900090009000900090)
private theorem q73xRead30Ok : q73xRead30.Valid 18 Sample.th := (q73xRead29Ok.block (m:=18) (code:=0x1770375037503750375028e0177028e0177028e0177028e017700900090009000900090) (by decide +kernel))
private def q73xRead31 : Source := ((((Grid.aux64512.th.append 256 Grid.aux72960.th).append 512 (Grid.aux73216.th.append 256 Grid.aux79104.th)).append 1024 ((Grid.aux79360.th.append 256 Grid.aux82944.th).append 512 (Grid.aux85504.th.append 256 Grid.aux91648.th))).append 2048 Grid.aux67072.th)
private theorem q73xRead31Ok : q73xRead31.Valid 2304 Sample.th := ((((Grid.certified64512.th.append Grid.certified72960.th).append (Grid.certified73216.th.append Grid.certified79104.th)).append ((Grid.certified79360.th.append Grid.certified82944.th).append (Grid.certified85504.th.append Grid.certified91648.th))).append Grid.certified67072.th)
private def q73xRead32 : Source := (q73xRead31.block 18 0x8a507a506a504a502a507a5058d06a5058d04a5036902a5016900a700a700a700a700a7)
private theorem q73xRead32Ok : q73xRead32.Valid 18 Sample.th := (q73xRead31Ok.block (m:=18) (code:=0x8a507a506a504a502a507a5058d06a5058d04a5036902a5016900a700a700a700a700a7) (by decide +kernel))
private def q73xRead33 : Source := (((Grid.page70656.discount.append 512 Grid.page76800.discount).append 1024 (Grid.page82944.discount.append 512 Grid.page89088.discount)).append 2048 Grid.page95232.discount)
private theorem q73xRead33Ok : q73xRead33.Valid 2560 Sample.v := (((Grid.verified70656.1.append Grid.verified76800.1).append (Grid.verified82944.1.append Grid.verified89088.1)).append Grid.verified95232.1)
private def q73xRead34 : Source := (q73xRead33.block 18 0x8000600040002000800080006000600040004000200020008000600040002000000)
private theorem q73xRead34Ok : q73xRead34.Valid 18 Sample.v := (q73xRead33Ok.block (m:=18) (code:=0x8000600040002000800080006000600040004000200020008000600040002000000) (by decide +kernel))
private def q73xRead35 : Source := (((Grid.page67584.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 Grid.page92160.price)
private theorem q73xRead35Ok : q73xRead35.Valid 2560 Sample.U := (((Grid.verified67584.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append Grid.verified92160.2)
private def q73xRead36 : Source := (q73xRead35.block 18 0x8000600040002000800080006000600040004000200020008000600040002000000)
private theorem q73xRead36Ok : q73xRead36.Valid 18 Sample.U := (q73xRead35Ok.block (m:=18) (code:=0x8000600040002000800080006000600040004000200020008000600040002000000) (by decide +kernel))
private def q73xRead37 : Source := (((Grid.page73728.price.append 512 Grid.page79872.price).append 1024 (Grid.page86016.price.append 512 Grid.page92160.price)).append 2048 Grid.page98304.price)
private theorem q73xRead37Ok : q73xRead37.Valid 2560 Sample.U := (((Grid.verified73728.2.append Grid.verified79872.2).append (Grid.verified86016.2.append Grid.verified92160.2)).append Grid.verified98304.2)
private def q73xRead38 : Source := (q73xRead37.block 18 0x108010601040102010801080106010601040104010201020108010601040102010001)
private theorem q73xRead38Ok : q73xRead38.Valid 18 Sample.U := (q73xRead37Ok.block (m:=18) (code:=0x108010601040102010801080106010601040104010201020108010601040102010001) (by decide +kernel))
private def q73xRead39 : Source := (((Grid.page70656.price.append 512 Grid.page76800.price).append 1024 (Grid.page82944.price.append 512 Grid.page89088.price)).append 2048 Grid.page95232.price)
private theorem q73xRead39Ok : q73xRead39.Valid 2560 Sample.U := (((Grid.verified70656.2.append Grid.verified76800.2).append (Grid.verified82944.2.append Grid.verified89088.2)).append Grid.verified95232.2)
private def q73xRead40 : Source := (q73xRead39.block 18 0x8000600040002000800080006000600040004000200020008000600040002000000)
private theorem q73xRead40Ok : q73xRead40.Valid 18 Sample.U := (q73xRead39Ok.block (m:=18) (code:=0x8000600040002000800080006000600040004000200020008000600040002000000) (by decide +kernel))
private def q73xRead41 : Source := (q73xRead39.block 18 0x108010601040102010801080106010601040104010201020108010601040102010001)
private theorem q73xRead41Ok : q73xRead41.Valid 18 Sample.U := (q73xRead39Ok.block (m:=18) (code:=0x108010601040102010801080106010601040104010201020108010601040102010001) (by decide +kernel))
private def q73xRead42 : Source := (Grid.page2560.discount.append 512 Grid.page3072.discount)
private theorem q73xRead42Ok : q73xRead42.Valid 1024 Sample.v := (Grid.verified2560.1.append Grid.verified3072.1)
private def q73xRead43 : Source := (q73xRead42.block 18 0x39402f50283020c0192029201d0029201d0024b01d001ce01d001d801d801d801d801d8)
private theorem q73xRead43Ok : q73xRead43.Valid 18 Sample.v := (q73xRead42Ok.block (m:=18) (code:=0x39402f50283020c0192029201d0029201d0024b01d001ce01d001d801d801d801d801d8) (by decide +kernel))
private def q73xRead44 : Source := (Grid.page0.discount.pull 18 0x10c864321ae0a1432850ca1432850ca150a8542a1)
private theorem q73xRead44Ok : q73xRead44.Valid 18 Sample.v :=
  (Grid.verified0.1.pullFull 18 0x10c864321ae0a1432850ca1432850ca150a8542a1)
def q73xInput : Cubes := ⟨⟨⟨packedWord(18,43,288248518093570048,0x6000000000090000000000c0000000000c00000000060000000000c0000000001200000000024000000000300000000006000000000060000000000c0000000006000000000090000000000c0000000000c00000000000000000000),true⟩,⟨packedWord(18,43,288250167361011712,0x6000000000090000000000c0000000000c00000000060000000000c0000000001200000000024000000000300000000006000000000060000000000c0000000006000000000090000000000c0000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(18,33,288230409137060577,0x189374bc700000000624dd2f1c0000000189374bc700000000624dd2f1c0000000189374bc7c49ba5e3e24dd2f1f126e978f89374bc7),true⟩,⟨packedWord(18,33,288230415734130344,0x3126e978f89374bc7c49ba5e3e24dd2f1f126e978f89374bc700000000624dd2f1c0000000189374bc700000000624dd2f1c0000000189374bc7c49ba5e3e24dd2f1f126e978f89374bc7),true⟩⟩,⟨⟨packedWord(18,49,288540687538847744,0xbb7c00000001193a000000008c9d00000000464e8000000023274000000005dbe000000002edf00000000176f800000000bb7c000000005dbe000000002edf00000000176f800000000bb7c000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(18,49,288643758164017152,0x2edf00000000176f800000000bb7c000000005dbe000000002edf000000000bb7c000000005dbe000000002edf00000000176f800000000bb7c000000005dbe000000002edf00000000176f8000000000000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(18,0,288231475663339520,0x0),true⟩,⟨packedWord(18,0,288256764430778368,0x0),true⟩⟩⟩
def q73xLeaf : LeafData := ⟨⟨⟨q73xRead2,q73xRead4⟩,⟨⟨packedWord(18,32,288230392794710016,0xd000000000000000d000000000000000d000000000000000d000000000000000d0000000d0000000d0000000d0000000d0000000),true⟩,⟨q73xRead5,q73xRead6⟩⟩,⟨⟨packedWord(18,37,288232118834692096,0x9e000000000000000027800000000000000009e000000000000000027800000000000000000000000000000000000000000000000000000),true⟩,⟨q73xRead8,q73xRead9⟩⟩,⟨packedWord(18,42,288256554999991893,0xfdf7df7e2580000000000fdf7df7e2580000000000fdf7df7e2580000000000fdf7df7e2580000000000000000000000000000000000000000000000000000),packedWord(18,43,288260918141372140,0x2c71c71c7d0d8e38e38fa1b1c71c71f43638e38e3e86c71c71c7d080000000000b1c71c71f4200000000002c71c71c7d080000000000b1c71c71f4200000000002c71c71c7d0800000000000000000000000000000000000000000000000000000)⟩,⟨q73xRead11,q73xRead14⟩,⟨⟨q73xRead16,⟨q73xRead18,q73xRead19⟩⟩,⟨q73xRead21,⟨q73xRead23,q73xRead24⟩⟩⟩,⟨q73xRead26,q73xRead28⟩,⟨q73xRead30,q73xRead32⟩,⟨⟨packedWord(18,33,288231475663339521,0x30c13e000b81170073895584889c782dc5a201e0000037c0000000400001188800000188000580bf000007bb801ba1ee400026d64000000000000000a0000006940000424a000299d1),packedWord(18,43,288231475664974702,0x2b3194b5767d663296aecfacc652d5d9f598ca5abb3eb3194b5767d663296aecf0062a18125d598ca5abb3c2831f54f3fd663296aecf538fd3885bb598ca5abb3d4e3f4e216e8000000000000003b86e220009cfbea44018fa5f4f6851c05268f0)⟩,⟨packedWord(18,43,288242243164131417,0xcf002cebb219e0059d76433c00b3aec867801675d90cf002cebb219e0059d7643935bcd711a67801675d93ee9c4b40b699e0059d7648703b95ca6267801675d921c0ee57298934cd27677824f9dc03c823ba476a0304000000000052a53115682),packedWord(18,45,288245739483177812,0x26a402ac19a535537f5078a99e5d1a54a44b42afcbc686218a4674404dcdda9fa94a162a92f3733b73497b3d71e6b854552f0adc9fc889ab59ade2298f0fb6ef67a87d266b3f8098d2600b15eeb62a005862d28358029f26d91a000000000000dcb420c2365)⟩,⟨packedWord(18,31,288230377623283965,0x1007c037000000000c94cdb03636912cb041cc29c994c62393298c472653188e4ca63121ce73c0393298c4afec9b48e4ca63156998dd1ad331ba35a663746b4cc6e8d6998dd1),packedWord(18,31,288230378103092576,0x1d0020b780000000000000000000000000000003a00416f740082dee80105bdd0020b7ba00416f740082dee80105bdd0020b7f3e634a5e7cc694bcf98d2979f31a52f3e634a5)⟩,⟨packedWord(18,40,288230376151711744,0xfda4eb93ab000000000000000000000000000000000000000000000000000000000000fb59966674fb5a802e43fb6cd9e569fce0c964dc0000000000),true⟩,⟨packedWord(18,41,288236911352150011,0x20ade6fe8f8b46810e6103d3c6cd9ed0f9ae3743e400000000008227dccdb38fe3095416a089f7336ce3f8c25505a5e603023a88fe309541687ac91023423f8c25505a239efc653011cf7e329808e7bf194c0473df8ca60239efc6530),true⟩⟩⟩,⟨⟨q73xRead34,none⟩,⟨⟨q73xRead36,q73xRead38⟩,⟨q73xRead40,q73xRead41⟩,q73xRead43,q73xRead44,⟨packedWord(18,15,288231475663339561,0x20a0000001220c607378000000002440488318063039bc737800001220c60737c140),packedWord(18,17,288231475663339708,0x248dc0000014383778815e0000000000a1c050e0dde06ef102bc815e0000014383778815f246e)⟩,⟨packedWord(18,24,288233595896593250,0xab4639a972d7a1d345823791ab4639ab4639a972d7a972d7a1d345a1d345823791823791ab4639a972d7a1d345823791000000),packedWord(18,24,288233595898478960,0xab4647a972e4a1d35182379bab4647ab4647a972e4a972e4a1d351a1d35182379b82379bab4647a972e4a1d35182379b000000)⟩,⟨packedWord(18,22,288233595905127318,0x297ee8a43b4e73b607e6f1697ee8a5fba290ed3a43b4e73b609ced81f9bc57e6f1697ee8a43b4e73b607e6f1400000),packedWord(18,22,288233595907013038,0x297eeba43b5a73b637e6f2297eeba5fbae90ed6a43b5a73b639ced8df9bc87e6f2297eeba43b5a73b637e6f2000000)⟩⟩,⟨⟨packedWord(18,31,288230377623283965,0x1007c037000000000c94cdb03636912cb041cc29c994c62393298c472653188e4ca63121ce73c0393298c4afec9b48e4ca63156998dd1ad331ba35a663746b4cc6e8d6998dd1),packedWord(18,31,288230378103092576,0x1d0020b780000000000000000000000000000003a00416f740082dee80105bdd0020b7ba00416f740082dee80105bdd0020b7f3e634a5e7cc694bcf98d2979f31a52f3e634a5),packedWord(18,31,288230377829559953,0x14fd2c908000000007eee5f4210b1b446766958a7843d6f4f087ade9e10f5bd3c21eb7ab328b6e4f087adec81c3f513c21eb7e3218375c64306eb8c860dd7190c1bae3218375),packedWord(18,31,288230377829559954,0x14fd2c908000000007eee5f4210b1b446766958a7843d6f4f087ade9e10f5bd3c21eb7ab328b6e4f087adec81c3f513c21eb7e3218375c64306eb8c860dd7190c1bae3218375)⟩,⟨packedWord(18,35,288230423109208797,0x1e2264ebb00000000017f25520266d30a73d4cef87b20000000002306172782fe4aa4048c185c9e19b4c29cf34ef31a74a677c3d915407c9b94503b23488a0764691140ec8d22281d91a44503b2348),packedWord(18,36,288230437564612592,0x68cb89caa00000000000000000000000000000000000035062a75368cb89caa35062a75368cb89caa35062a75368cb89caa35062a75368cb89caa8a3d338338a3d338338a3d338338a3d338338a3d33833),packedWord(18,35,288230429372815780,0x26cecd6520000000000ef0023d03e16ce1acc1db17038dc21901363f15ee4837086404d8fc57b92130e0f63163f15ee48736181d298fc57b9261ccfde43c399fbc878733f790f0e67ef21e1ccfde43),packedWord(18,35,288230429372815781,0x26cecd6520000000000ef0023d03e16ce1acc1db17038dc21901363f15ee4837086404d8fc57b92130e0f63163f15ee48736181d298fc57b9261ccfde43c399fbc878733f790f0e67ef21e1ccfde43)⟩,⟨packedWord(18,19,288231475662889226,0x6da94d96d5a1d82ab3d6da94db529b2dab65b568760d0ec1559eaab3d6da94d96d5a1d82ab3d00000),packedWord(18,17,288231475663239051,0x18780c20d5d3c261cd8780c3c06106b083574f0ba784c39a61cd8780c20d5d3c261cc0000),packedWord(18,18,288231475663126820,0x33cd2cd69b1584a15e33cd2cf34b35a6cd69b1584c56128578a15e33cd2cd69b1584a15e00000),packedWord(18,18,288231475663126821,0x33cd2cd69b1584a15e33cd2cf34b35a6cd69b1584c56128578a15e33cd2cd69b1584a15e00000)⟩,⟨packedWord(18,0,288230376151711744,0x0),packedWord(18,0,288230376151711744,0x0),packedWord(18,0,288230376151711744,0x0),packedWord(18,0,288230376151711744,0x0)⟩,⟨packedWord(18,26,288231475622276644,0x27070139a6ca764daabe767ec1e70f6469c3d91a6b663c9ad98f253d142949c31df3697378a61a6717f399b7241a5d219984a016cc409a1),packedWord(18,23,288231475657043961,0x5fb5cbbced4d639a71ff8945fd3d2bfa7a57bfb7af7f6f5b48abb691572a84fa5509f5fe2d5be85f571e6ca7fca597f3a1),packedWord(18,24,288231475646977165,0xf86d70f5e3d3e9607db3a0d6f8bf8df8bf8df6da5ff6da5fed5a0bed06d9c4f2ebc0fa2af90b88f7b23cf0cfc3d1f2df47a79f),packedWord(18,24,288231475646977166,0xf86d70f5e3d3e9607db3a0d6f8bf8df8bf8df6da5ff6da5fed5a0bed06d9c4f2ebc0fa2af90b88f7b23cf0cfc3d1f2df47a79f)⟩⟩,⟨packedWord(18,24,288233595896593250,0xab4639a972d7a1d345823791ab4639ab4639a972d7a972d7a1d345a1d345823791823791ab4639a972d7a1d345823791000000),packedWord(18,22,288233595907013038,0x297eeba43b5a73b637e6f2297eeba5fbae90ed6a43b5a73b639ced8df9bc87e6f2297eeba43b5a73b637e6f2000000),packedWord(18,23,288233595903250502,0x54608aa6f7833efe7601b23d4608aa8c1154def069bde0cfbf9d9f7f3b00d91e01b23d4608aa6f7833efe7601b23800000),packedWord(18,23,288233595903250503,0x54608aa6f7833efe7601b23d4608aa8c1154def069bde0cfbf9d9f7f3b00d91e01b23d4608aa6f7833efe7601b23800000)⟩,⟨packedWord(18,0,288230376151711744,0x0),packedWord(18,0,288230376151711744,0x0),packedWord(18,0,288230376151711744,0x0),packedWord(18,0,288230376151711744,0x0)⟩,⟨⟨packedWord(18,42,288256554999991893,0xfdf7df7e2580000000000fdf7df7e2580000000000fdf7df7e2580000000000fdf7df7e2580000000000000000000000000000000000000000000000000000),packedWord(18,43,288260918141372140,0x2c71c71c7d0d8e38e38fa1b1c71c71f43638e38e3e86c71c71c7d080000000000b1c71c71f4200000000002c71c71c7d080000000000b1c71c71f4200000000002c71c71c7d0800000000000000000000000000000000000000000000000000000),packedWord(18,43,288258568757552327,0x11181181112223023022244460460444888c08c08891118118111200000000000952f2466d3a0000000000254bc919b4e80000000000952f2466d3a0000000000254bc919b4e800000000000000000000000000000000000000000000000000000),packedWord(18,43,288258568757552328,0x11181181112223023022244460460444888c08c08891118118111200000000000952f2466d3a0000000000254bc919b4e80000000000952f2466d3a0000000000254bc919b4e800000000000000000000000000000000000000000000000000000)⟩,⟨packedWord(18,0,288230376151711744,0x0),packedWord(18,0,288230376151711744,0x0),packedWord(18,0,288230376151711744,0x0),packedWord(18,0,288230376151711744,0x0)⟩,packedWord(18,0,288230376151711744,0x0),packedWord(18,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q73xLeafValid : q73xLeaf.Valid 18 := ⟨⟨⟨q73xRead2Ok,q73xRead4Ok⟩,⟨q73xRead5Ok,q73xRead6Ok⟩,⟨q73xRead8Ok,q73xRead9Ok⟩,⟨q73xRead11Ok,q73xRead14Ok⟩,⟨⟨q73xRead16Ok,⟨q73xRead18Ok,q73xRead19Ok⟩⟩,⟨q73xRead21Ok,⟨q73xRead23Ok,q73xRead24Ok⟩⟩⟩,⟨q73xRead26Ok,q73xRead28Ok⟩,⟨q73xRead30Ok,q73xRead32Ok⟩⟩,⟨⟨q73xRead34Ok,(by intro t ht; cases ht)⟩,⟨⟨q73xRead36Ok,q73xRead38Ok⟩,⟨q73xRead40Ok,q73xRead41Ok⟩,q73xRead43Ok,q73xRead44Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q73xCheck : Wide.direct q73xLeaf 18 pMiddleFour .post q73xInput = true := by decide +kernel
theorem q73xDone  : Solved pMiddleFour .post 1 18 q73xInput := Wide.direct_correct q73xLeafValid q73xCheck
end FreeOrder.FullInfo.Packed.GenFourPost
