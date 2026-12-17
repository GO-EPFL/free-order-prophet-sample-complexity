import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page39
import FreeOrder.FullInfo.AuxGrid.Page47
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile55808
import FreeOrder.FullInfo.HighGrid.Tile63488
import FreeOrder.FullInfo.HighGrid.Tile64512
import FreeOrder.FullInfo.HighGrid.Tile67584
import FreeOrder.FullInfo.HighGrid.Tile73728
import FreeOrder.FullInfo.HighGrid.Tile74240
import FreeOrder.FullInfo.HighGrid.Tile79872
import FreeOrder.FullInfo.HighGrid.Tile84480
import FreeOrder.FullInfo.HighGrid.Tile86016
import FreeOrder.FullInfo.HighGrid.Tile92160
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page13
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
import FreeOrder.FullInfo.PriceGrid.Page28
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
namespace FreeOrder.FullInfo.Packed.GenFivePost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q63xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q63xRead1Ok : q63xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q63xRead2 : Source := (q63xRead1.block 17 0x8000600040002000000040002000000080008000800060006000600040002000000)
private theorem q63xRead2Ok : q63xRead2.Valid 17 Sample.v := (q63xRead1Ok.block (m:=17) (code:=0x8000600040002000000040002000000080008000800060006000600040002000000) (by decide +kernel))
private def q63xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q63xRead3Ok : q63xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q63xRead4 : Source := (q63xRead3.block 17 0x8000600040002000000040002000000080008000800060006000600040002000000)
private theorem q63xRead4Ok : q63xRead4.Valid 17 Sample.v := (q63xRead3Ok.block (m:=17) (code:=0x8000600040002000000040002000000080008000800060006000600040002000000) (by decide +kernel))
private def q63xRead5 : Source := (Grid.page0.discount.pull 17 0x572b95cae572b95cae652b95cca572b95cae57)
private theorem q63xRead5Ok : q63xRead5.Valid 17 Sample.v :=
  (Grid.verified0.1.pullFull 17 0x572b95cae572b95cae652b95cca572b95cae57)
private def q63xRead6 : Source := (Grid.page0.discount.pull 17 0x582c160b0582c160b0662c160cc582c160b058)
private theorem q63xRead6Ok : q63xRead6.Valid 17 Sample.v :=
  (Grid.verified0.1.pullFull 17 0x582c160b0582c160b0662c160cc582c160b058)
private def q63xRead7 : Source := (Grid.page5632.discount.append 512 Grid.page6144.discount)
private theorem q63xRead7Ok : q63xRead7.Valid 1024 Sample.v := (Grid.verified5632.1.append Grid.verified6144.1)
private def q63xRead8 : Source := (q63xRead7.block 17 0x1340134013401340134013401340134013402350134013402350134013401340134)
private theorem q63xRead8Ok : q63xRead8.Valid 17 Sample.v := (q63xRead7Ok.block (m:=17) (code:=0x1340134013401340134013401340134013402350134013402350134013401340134) (by decide +kernel))
private def q63xRead9 : Source := (q63xRead7.block 17 0x1350135013501350135013501350135013502360135013502360135013501350135)
private theorem q63xRead9Ok : q63xRead9.Valid 17 Sample.v := (q63xRead7Ok.block (m:=17) (code:=0x1350135013501350135013501350135013502360135013502360135013501350135) (by decide +kernel))
private def q63xRead10 : Source := ((((Grid.page3584.discount.append 512 Grid.page9728.discount).append 1024 (Grid.page15872.discount.append 512 Grid.page22016.discount)).append 2048 ((Grid.page11264.discount.append 512 Grid.page1024.discount).append 1024 (Grid.page28160.discount.append 512 Grid.page17408.discount))).append 4096 (Grid.page7168.discount.append 512 Grid.page0.discount))
private theorem q63xRead10Ok : q63xRead10.Valid 5120 Sample.v := ((((Grid.verified3584.1.append Grid.verified9728.1).append (Grid.verified15872.1.append Grid.verified22016.1)).append ((Grid.verified11264.1.append Grid.verified1024.1).append (Grid.verified28160.1.append Grid.verified17408.1))).append (Grid.verified7168.1.append Grid.verified0.1))
private def q63xRead11 : Source := (q63xRead10.block 17 0x1200120012001200120012001200120011250e3f0da30b25083f07a305a303a301a3)
private theorem q63xRead11Ok : q63xRead11.Valid 17 Sample.v := (q63xRead10Ok.block (m:=17) (code:=0x1200120012001200120012001200120011250e3f0da30b25083f07a305a303a301a3) (by decide +kernel))
private def q63xRead12 : Source := ((((Grid.page32768.discount.append 512 Grid.page38912.discount).append 1024 (Grid.page45056.discount.append 512 Grid.page51200.discount)).append 2048 ((Grid.page43520.discount.append 512 Grid.page35840.discount).append 1024 (Grid.page57344.discount.append 512 Grid.page49664.discount))).append 4096 (((Grid.page41984.discount.append 512 Grid.page25088.discount).append 1024 (Grid.page31232.discount.append 512 Grid.page37376.discount)).append 2048 ((Grid.page8704.discount.append 512 Grid.page14848.discount).append 1024 (Grid.page20992.discount.append 512 Grid.page27136.discount))))
private theorem q63xRead12Ok : q63xRead12.Valid 8192 Sample.v := ((((Grid.verified32768.1.append Grid.verified38912.1).append (Grid.verified45056.1.append Grid.verified51200.1)).append ((Grid.verified43520.1.append Grid.verified35840.1).append (Grid.verified57344.1.append Grid.verified49664.1))).append (((Grid.verified41984.1.append Grid.verified25088.1).append (Grid.verified31232.1.append Grid.verified37376.1)).append ((Grid.verified8704.1.append Grid.verified14848.1).append (Grid.verified20992.1.append Grid.verified27136.1))))
private def q63xRead13 : Source := ((q63xRead12.block 16 0x1f591d591b59195916581458125810fe0e580dd70afe085807d705d703d701d7).append 16 (Grid.page33280.discount.block 1 0x159))
private theorem q63xRead13Ok : q63xRead13.Valid 17 Sample.v := ((q63xRead12Ok.block (m:=16) (code:=0x1f591d591b59195916581458125810fe0e580dd70afe085807d705d703d701d7) (by decide +kernel)).append (Grid.verified33280.1.block (m:=1) (code:=0x159) (by decide +kernel)))
private def q63xRead14 : Source := ((Grid.aux40448.phi.append 256 Grid.aux48384.phi).append 512 (Grid.aux56064.phi.append 256 Grid.aux64512.phi))
private theorem q63xRead14Ok : q63xRead14.Valid 1024 Sample.phi := ((Grid.certified40448.phi.append Grid.certified48384.phi).append (Grid.certified56064.phi.append Grid.certified64512.phi))
private def q63xRead15 : Source := (q63xRead14.block 17 0x3a603a603a603a603a601a701a701a7020101a70028020101a70028002800280028)
private theorem q63xRead15Ok : q63xRead15.Valid 17 Sample.phi := (q63xRead14Ok.block (m:=17) (code:=0x3a603a603a603a603a601a701a701a7020101a70028020101a70028002800280028) (by decide +kernel))
private def q63xRead16 : Source := ((Grid.aux40448.dphi.append 256 Grid.aux48384.dphi).append 512 (Grid.aux56064.dphi.append 256 Grid.aux64512.dphi))
private theorem q63xRead16Ok : q63xRead16.Valid 1024 Sample.dphi := ((Grid.certified40448.dphi.append Grid.certified48384.dphi).append (Grid.certified56064.dphi.append Grid.certified64512.dphi))
private def q63xRead17 : Source := (q63xRead16.block 17 0x3a603a603a603a603a601a701a701a7020101a70028020101a70028002800280028)
private theorem q63xRead17Ok : q63xRead17.Valid 17 Sample.dphi := (q63xRead16Ok.block (m:=17) (code:=0x3a603a603a603a603a601a701a701a7020101a70028020101a70028002800280028) (by decide +kernel))
private def q63xRead18 : Source := (q63xRead16.block 17 0x3a703a703a703a703a701a801a801a8020201a80029020201a80029002900290029)
private theorem q63xRead18Ok : q63xRead18.Valid 17 Sample.dphi := (q63xRead16Ok.block (m:=17) (code:=0x3a703a703a703a703a701a801a801a8020201a80029020201a80029002900290029) (by decide +kernel))
private def q63xRead19 : Source := (((Grid.aux63488.phi.append 256 Grid.aux74496.phi).append 512 (Grid.aux84480.phi.append 256 Grid.aux67584.phi)).append 1024 ((Grid.aux73728.phi.append 256 Grid.aux79872.phi).append 512 (Grid.aux86016.phi.append 256 Grid.aux92160.phi)))
private theorem q63xRead19Ok : q63xRead19.Valid 2048 Sample.phi := (((Grid.certified63488.phi.append Grid.certified74496.phi).append (Grid.certified84480.phi.append Grid.certified67584.phi)).append ((Grid.certified73728.phi.append Grid.certified79872.phi).append (Grid.certified86016.phi.append Grid.certified92160.phi)))
private def q63xRead20 : Source := (q63xRead19.block 17 0x7cc06cc05cc04cc03cc05cc04cc03cc02da01c0005c02da01c0005c005c005c005c)
private theorem q63xRead20Ok : q63xRead20.Valid 17 Sample.phi := (q63xRead19Ok.block (m:=17) (code:=0x7cc06cc05cc04cc03cc05cc04cc03cc02da01c0005c02da01c0005c005c005c005c) (by decide +kernel))
private def q63xRead21 : Source := (((Grid.aux63488.dphi.append 256 Grid.aux74496.dphi).append 512 (Grid.aux84480.dphi.append 256 Grid.aux67584.dphi)).append 1024 ((Grid.aux73728.dphi.append 256 Grid.aux79872.dphi).append 512 (Grid.aux86016.dphi.append 256 Grid.aux92160.dphi)))
private theorem q63xRead21Ok : q63xRead21.Valid 2048 Sample.dphi := (((Grid.certified63488.dphi.append Grid.certified74496.dphi).append (Grid.certified84480.dphi.append Grid.certified67584.dphi)).append ((Grid.certified73728.dphi.append Grid.certified79872.dphi).append (Grid.certified86016.dphi.append Grid.certified92160.dphi)))
private def q63xRead22 : Source := (q63xRead21.block 17 0x7cc06cc05cc04cc03cc05cc04cc03cc02da01c0005c02da01c0005c005c005c005c)
private theorem q63xRead22Ok : q63xRead22.Valid 17 Sample.dphi := (q63xRead21Ok.block (m:=17) (code:=0x7cc06cc05cc04cc03cc05cc04cc03cc02da01c0005c02da01c0005c005c005c005c) (by decide +kernel))
private def q63xRead23 : Source := (q63xRead21.block 17 0x7cd06cd05cd04cd03cd05cd04cd03cd02db01c1005d02db01c1005d005d005d005d)
private theorem q63xRead23Ok : q63xRead23.Valid 17 Sample.dphi := (q63xRead21Ok.block (m:=17) (code:=0x7cd06cd05cd04cd03cd05cd04cd03cd02db01c1005d02db01c1005d005d005d005d) (by decide +kernel))
private def q63xRead24 : Source := ((Grid.aux40448.sinc.append 256 Grid.aux48384.sinc).append 512 (Grid.aux56064.sinc.append 256 Grid.aux64512.sinc))
private theorem q63xRead24Ok : q63xRead24.Valid 1024 Sample.sinc := ((Grid.certified40448.sinc.append Grid.certified48384.sinc).append (Grid.certified56064.sinc.append Grid.certified64512.sinc))
private def q63xRead25 : Source := (q63xRead24.block 17 0x3a603a603a603a603a601a701a701a7020101a70028020101a70028002800280028)
private theorem q63xRead25Ok : q63xRead25.Valid 17 Sample.sinc := (q63xRead24Ok.block (m:=17) (code:=0x3a603a603a603a603a601a701a701a7020101a70028020101a70028002800280028) (by decide +kernel))
private def q63xRead26 : Source := (((Grid.aux63488.sinc.append 256 Grid.aux74496.sinc).append 512 (Grid.aux84480.sinc.append 256 Grid.aux67584.sinc)).append 1024 ((Grid.aux73728.sinc.append 256 Grid.aux79872.sinc).append 512 (Grid.aux86016.sinc.append 256 Grid.aux92160.sinc)))
private theorem q63xRead26Ok : q63xRead26.Valid 2048 Sample.sinc := (((Grid.certified63488.sinc.append Grid.certified74496.sinc).append (Grid.certified84480.sinc.append Grid.certified67584.sinc)).append ((Grid.certified73728.sinc.append Grid.certified79872.sinc).append (Grid.certified86016.sinc.append Grid.certified92160.sinc)))
private def q63xRead27 : Source := (q63xRead26.block 17 0x7cd06cd05cd04cd03cd05cd04cd03cd02db01c1005d02db01c1005d005d005d005d)
private theorem q63xRead27Ok : q63xRead27.Valid 17 Sample.sinc := (q63xRead26Ok.block (m:=17) (code:=0x7cd06cd05cd04cd03cd05cd04cd03cd02db01c1005d02db01c1005d005d005d005d) (by decide +kernel))
private def q63xRead28 : Source := ((Grid.aux40448.th.append 256 Grid.aux48384.th).append 512 (Grid.aux56064.th.append 256 Grid.aux64512.th))
private theorem q63xRead28Ok : q63xRead28.Valid 1024 Sample.th := ((Grid.certified40448.th.append Grid.certified48384.th).append (Grid.certified56064.th.append Grid.certified64512.th))
private def q63xRead29 : Source := (q63xRead28.block 17 0x3a603a603a603a603a601a701a701a7020101a70028020101a70028002800280028)
private theorem q63xRead29Ok : q63xRead29.Valid 17 Sample.th := (q63xRead28Ok.block (m:=17) (code:=0x3a603a603a603a603a601a701a701a7020101a70028020101a70028002800280028) (by decide +kernel))
private def q63xRead30 : Source := (((Grid.aux63488.th.append 256 Grid.aux74496.th).append 512 (Grid.aux84480.th.append 256 Grid.aux67584.th)).append 1024 ((Grid.aux73728.th.append 256 Grid.aux79872.th).append 512 (Grid.aux86016.th.append 256 Grid.aux92160.th)))
private theorem q63xRead30Ok : q63xRead30.Valid 2048 Sample.th := (((Grid.certified63488.th.append Grid.certified74496.th).append (Grid.certified84480.th.append Grid.certified67584.th)).append ((Grid.certified73728.th.append Grid.certified79872.th).append (Grid.certified86016.th.append Grid.certified92160.th)))
private def q63xRead31 : Source := (q63xRead30.block 17 0x7cd06cd05cd04cd03cd05cd04cd03cd02db01c1005d02db01c1005d005d005d005d)
private theorem q63xRead31Ok : q63xRead31.Valid 17 Sample.th := (q63xRead30Ok.block (m:=17) (code:=0x7cd06cd05cd04cd03cd05cd04cd03cd02db01c1005d02db01c1005d005d005d005d) (by decide +kernel))
private def q63xRead32 : Source := (((Grid.page70656.discount.append 512 Grid.page76800.discount).append 1024 (Grid.page82944.discount.append 512 Grid.page89088.discount)).append 2048 Grid.page95232.discount)
private theorem q63xRead32Ok : q63xRead32.Valid 2560 Sample.v := (((Grid.verified70656.1.append Grid.verified76800.1).append (Grid.verified82944.1.append Grid.verified89088.1)).append Grid.verified95232.1)
private def q63xRead33 : Source := (q63xRead32.block 17 0x8000600040002000000040002000000080008000800060006000600040002000000)
private theorem q63xRead33Ok : q63xRead33.Valid 17 Sample.v := (q63xRead32Ok.block (m:=17) (code:=0x8000600040002000000040002000000080008000800060006000600040002000000) (by decide +kernel))
private def q63xRead34 : Source := (((Grid.page67584.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 Grid.page92160.price)
private theorem q63xRead34Ok : q63xRead34.Valid 2560 Sample.U := (((Grid.verified67584.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append Grid.verified92160.2)
private def q63xRead35 : Source := (q63xRead34.block 17 0x8000600040002000000040002000000080008000800060006000600040002000000)
private theorem q63xRead35Ok : q63xRead35.Valid 17 Sample.U := (q63xRead34Ok.block (m:=17) (code:=0x8000600040002000000040002000000080008000800060006000600040002000000) (by decide +kernel))
private def q63xRead36 : Source := (((Grid.page73728.price.append 512 Grid.page79872.price).append 1024 (Grid.page86016.price.append 512 Grid.page92160.price)).append 2048 Grid.page98304.price)
private theorem q63xRead36Ok : q63xRead36.Valid 2560 Sample.U := (((Grid.verified73728.2.append Grid.verified79872.2).append (Grid.verified86016.2.append Grid.verified92160.2)).append Grid.verified98304.2)
private def q63xRead37 : Source := (q63xRead36.block 17 0x8010601040102010001040102010001080108010801060106010601040102010001)
private theorem q63xRead37Ok : q63xRead37.Valid 17 Sample.U := (q63xRead36Ok.block (m:=17) (code:=0x8010601040102010001040102010001080108010801060106010601040102010001) (by decide +kernel))
private def q63xRead38 : Source := (((Grid.page70656.price.append 512 Grid.page76800.price).append 1024 (Grid.page82944.price.append 512 Grid.page89088.price)).append 2048 Grid.page95232.price)
private theorem q63xRead38Ok : q63xRead38.Valid 2560 Sample.U := (((Grid.verified70656.2.append Grid.verified76800.2).append (Grid.verified82944.2.append Grid.verified89088.2)).append Grid.verified95232.2)
private def q63xRead39 : Source := (q63xRead38.block 17 0x8000600040002000000040002000000080008000800060006000600040002000000)
private theorem q63xRead39Ok : q63xRead39.Valid 17 Sample.U := (q63xRead38Ok.block (m:=17) (code:=0x8000600040002000000040002000000080008000800060006000600040002000000) (by decide +kernel))
private def q63xRead40 : Source := (q63xRead38.block 17 0x8010601040102010001040102010001080108010801060106010601040102010001)
private theorem q63xRead40Ok : q63xRead40.Valid 17 Sample.U := (q63xRead38Ok.block (m:=17) (code:=0x8010601040102010001040102010001080108010801060106010601040102010001) (by decide +kernel))
private def q63xRead41 : Source := (((Grid.page3072.discount.pull 9 0x15753e6aaea7cd66b359a).append 9 (Grid.page3584.discount.pull 3 0x164b259)).append 12 ((Grid.page3072.discount.pull 3 0x74e8eb5).append 3 (Grid.page3584.discount.pull 2 0x1b85a)))
private theorem q63xRead41Ok : q63xRead41.Valid 17 Sample.v :=
  (((Grid.verified3072.1.pullFull 9 0x15753e6aaea7cd66b359a).append (Grid.verified3584.1.pullFull 3 0x164b259)).append ((Grid.verified3072.1.pullFull 3 0x74e8eb5).append (Grid.verified3584.1.pullFull 2 0x1b85a)))
private def q63xRead42 : Source := (((Grid.page0.discount.pull 12 0x5e2f178d95e2f1b2bc5e2f178bc).append 12 (Grid.page512.discount.slice 31 1)).append 13 (Grid.page0.discount.pull 4 0x5e2f178bc))
private theorem q63xRead42Ok : q63xRead42.Valid 17 Sample.v :=
  (((Grid.verified0.1.pullFull 12 0x5e2f178d95e2f1b2bc5e2f178bc).append (Grid.verified512.1.slice (i:=31) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 4 0x5e2f178bc))
def q63xInput : Cubes := ⟨⟨⟨packedWord(17,43,288248518093570048,0x6000000000090000000000c0000000000c000000000000000000006000000000060000000000000000000060000000000c00000000018000000000240000000004800000000090000000000c0000000000c00000000000000000000),true⟩,⟨packedWord(17,43,288250167361011712,0x6000000000090000000000c0000000000c000000000000000000006000000000060000000000000000000060000000000c00000000018000000000240000000004800000000090000000000c0000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(17,33,288230422331200110,0x1a9fbe76d0000000000000000353f7ceda00000000000000000000000000000000000000000),true⟩,⟨packedWord(17,33,288230429478025691,0x1a9fbe76dd4fdf3b6ea7ef9db753f7cedba9fbe76dd4fdf3b6ea7ef9db753f7cedba9fbe76d000000006a7ef9db753f7ceda00000000d4fdf3b6ea7ef9db753f7cedba9fbe76d),true⟩⟩,⟨⟨packedWord(17,48,288489152226263040,0x8c9d000000008c9d000000008c9d000000008c9d000000008c9d000000002edf000000002edf000000002edf000000002edf000000002edf000000000000000000002edf000000002edf00000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(17,49,288540687538847744,0x1d4b600000000ea5b00000000752d800000003a96c00000001d4b6000000002edf00000000176f800000000bb7c000000005dbe000000002edf000000000000000000000bb7c000000005dbe000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(17,0,288231475663339520,0x0),true⟩,⟨packedWord(17,0,288256764430778368,0x0),true⟩⟩⟩
def q63xLeaf : LeafData := ⟨⟨⟨q63xRead2,q63xRead4⟩,⟨⟨packedWord(17,32,288230399505596416,0xe00000000000000000000000e00000000000000000000000000000000000000000000000),true⟩,⟨q63xRead5,q63xRead6⟩⟩,⟨⟨packedWord(17,37,288231970658320384,0x80800000000000000000000000010100000000000000000000000000000000000000000000),true⟩,⟨q63xRead8,q63xRead9⟩⟩,⟨packedWord(17,42,288250367272216656,0x9bf3861e6400000000000000000000026fce187990000000000000000000000000000000000000000000),packedWord(17,42,288253046494552545,0x330e3386eaccc38ce1bab330e3386eaccc38ce1bab330e3386eaccc38ce1bab330e3386eaccc38ce1bab00000000000cc38ce1bab330e3386eac0000000000330e3386eaccc38ce1bab330e3386eaccc38ce1bab330e3386eac)⟩,⟨q63xRead11,q63xRead13⟩,⟨⟨q63xRead15,⟨q63xRead17,q63xRead18⟩⟩,⟨q63xRead20,⟨q63xRead22,q63xRead23⟩⟩⟩,⟨q63xRead25,q63xRead27⟩,⟨q63xRead29,q63xRead31⟩,⟨⟨packedWord(17,17,288231475663339520,0x4be000f00000be88026d0006003cc263b7ff8),packedWord(17,41,288231475663339520,0x6e0a1bfe7000676fde3000003a5df636fde9456e0104ae128e0000928b3a0005c03259403a24a45782a368c8cbc)⟩,⟨packedWord(17,43,288239029965273596,0x1386655b9d9270ccab73b24e19956e7649c332adcec9386655b9d9270ccab73b24e19956e7649c332adcec800000000004cf1376e2a253caf1c272955c8a2edfd9ec3052066f28f2005147c497a57490bc4bb2223a14d57360dab08),packedWord(17,44,288241776701739486,0xd6f2ebdd714d696aa5c3edd4fb56c0976cdf1c7e853cb15ea7e9f98d7030e89023d6dee25c215d63d19629a5000000000001a9bec4ded41a9e8ac2568a3f2ac7ace41a6d07a0eed1a9e3667b5f1a9993f4dec1a451937bb2d6f04ce0d8f)⟩,⟨packedWord(17,31,288230378199600362,0x11657b164aecbbecf3742792c40d29b687f53c8d0fea791a1fd4f2343fa9e4687f53c9b8967469a1fd4f2343fa9e4dc4b3a35b896746b712ce8d6e259d1a),packedWord(17,31,288230379076187855,0x73cbe66ce797ccd9cf2f99b39e5f33673cbe66da09277d5cf2f99b39e5f336d0493beba09277d74124efae8249df5)⟩,⟨packedWord(17,40,288230376151711744,0xfd0c0323acfa974f1582fa910270d90000000000fb106db33efa918abb8afa9c3cf1defb74371c060000000000),true⟩,⟨packedWord(17,40,288235868691864722,0xd5ec332875a36b76141d6f1543769a38b26b6d2b0000000000a2ee37a2d6a2ee37a2d6a2ee37a2d63ed98a2dc6a2ee37a2d65900c2c7133ed98a2dc6a2ee37a2d65900c2c7135900c2c7135900c2c7135900c2c713),true⟩⟩⟩,⟨⟨q63xRead33,none⟩,⟨⟨q63xRead35,q63xRead37⟩,⟨q63xRead39,q63xRead40⟩,q63xRead41,q63xRead42,⟨packedWord(17,15,288231475663339561,0x1220c60737c140063039be0a0000000000000048809101220c60737c140),packedWord(17,17,288231475663339708,0x14383778815f246e06ef102be48dc0000000000000050e0287014383778815f246e)⟩,⟨packedWord(17,24,288233595896593250,0xab4639a972d7a1d345823791000000a1d345823791000000ab4639ab4639ab4639a972d7a972d7a972d7a1d345823791000000),packedWord(17,24,288233595898478960,0xab4647a972e4a1d35182379b000000a1d35182379b000000ab4647ab4647ab4647a972e4a972e4a972e4a1d35182379b000000)⟩,⟨packedWord(17,22,288233595905127318,0x297ee8a43b4e73b607e6f14000009ced81f9bc500000297ee8a5fba297ee8a43b4e90ed3a43b4e73b607e6f1400000),packedWord(17,22,288233595907013038,0x297eeba43b5a73b637e6f20000009ced8df9bc800000297eeba5fbae97eeba43b5a90ed6a43b5a73b637e6f2000000)⟩⟩,⟨⟨packedWord(17,31,288230378199600362,0x11657b164aecbbecf3742792c40d29b687f53c8d0fea791a1fd4f2343fa9e4687f53c9b8967469a1fd4f2343fa9e4dc4b3a35b896746b712ce8d6e259d1a),packedWord(17,31,288230379076187855,0x73cbe66ce797ccd9cf2f99b39e5f33673cbe66da09277d5cf2f99b39e5f336d0493beba09277d74124efae8249df5),packedWord(17,31,288230378560626483,0xbb1360230c105a498bec099aa3663b6f1ca5a6de394b4dbc72969b78e52d36f1ca5a7b6a055e5bc72969b78e52d3db502af3b6a055e76d40abceda81579),packedWord(17,31,288230378560626484,0xbb1360230c105a498bec099aa3663b6f1ca5a6de394b4dbc72969b78e52d36f1ca5a7b6a055e5bc72969b78e52d3db502af3b6a055e76d40abceda81579)⟩,⟨packedWord(17,35,288230422840490796,0x17a9ff6fe6590c439948b0469cbb76b21a932c8621cca458234e5dbb590d48f03ff3414e0b0fcc527e71ec20781ff9a0a70587e6293f38f61127e71ec224fce3d8449f9c7b08),packedWord(17,36,288230441635130919,0x4ab9122bf4ab9122bf4ab9122bf22ec2e1ea4ab9122bf845af7b0022ec2e1ea4ab9122bf845af7b00845af7b00845af7b00845af7b00),packedWord(17,35,288230430663274105,0xfaf5df444142abd08cbf9a437237b162674cd74355499ae86aaa12fb9e7b98186c9246d58f19378cbe75ca4c0c3649236ac78c9bc65f3ae538cbe75ca7197ceb94e32f9d729),packedWord(17,35,288230430663274106,0xfaf5df444142abd08cbf9a437237b162674cd74355499ae86aaa12fb9e7b98186c9246d58f19378cbe75ca4c0c3649236ac78c9bc65f3ae538cbe75ca7197ceb94e32f9d729)⟩,⟨packedWord(17,19,288231475662889226,0x6da94d96d5a1d82ab3d00000d0ec1559e800006da94db529b6a5365b56cb6ad96d5a1d82ab3d00000),packedWord(17,17,288231475663239051,0x18780c20d5d3c261cc0000ba784c39800018780c3c061e030835841ac20d5d3c261cc0000),packedWord(17,18,288231475663126820,0x33cd2cd69b1584a15e00000c56128578000033cd2cf34b3cd2cd69b35a6cd69b1584a15e00000),packedWord(17,18,288231475663126821,0x33cd2cd69b1584a15e00000c56128578000033cd2cf34b3cd2cd69b35a6cd69b1584a15e00000)⟩,⟨packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0)⟩,⟨packedWord(17,25,288231475633767784,0x1c1b267de6ce9ea2bf3aaad538000000d6e52ad8ca45c2964bbc227f5e113faf09b1bf7ce385be71c2dfd193ecc8b02f63a2a800a9a),packedWord(17,23,288231475657043961,0x5fd3d2bdfdbd6d22ae5509f000000b8f3653fe52cbf9d0dfe2d5bfc5ab7fa95efa17d5f42fabeca117448d6952a823ed73),packedWord(17,24,288231475649691232,0xcf5f6dcda058c4ee9a9fa1d3000000c765f0a8890c1e3dcccfa1b5cfa1b5cfc7b3ce4869ce4869ceb458c94a65b1056744456f),packedWord(17,24,288231475649691233,0xcf5f6dcda058c4ee9a9fa1d3000000c765f0a8890c1e3dcccfa1b5cfa1b5cfc7b3ce4869ce4869ceb458c94a65b1056744456f)⟩⟩,⟨packedWord(17,24,288233595896593250,0xab4639a972d7a1d345823791000000a1d345823791000000ab4639ab4639ab4639a972d7a972d7a972d7a1d345823791000000),packedWord(17,22,288233595907013038,0x297eeba43b5a73b637e6f20000009ced8df9bc800000297eeba5fbae97eeba43b5a90ed6a43b5a73b637e6f2000000),packedWord(17,23,288233595903250502,0x54608aa6f7833efe7601b238000009f7f3b00d91c0000054608aa8c11551822a9bde0d37bc1a6f7833efe7601b23800000),packedWord(17,23,288233595903250503,0x54608aa6f7833efe7601b238000009f7f3b00d91c0000054608aa8c11551822a9bde0d37bc1a6f7833efe7601b23800000)⟩,⟨packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0)⟩,⟨⟨packedWord(17,42,288250367272216656,0x9bf3861e6400000000000000000000026fce187990000000000000000000000000000000000000000000),packedWord(17,42,288253046494552545,0x330e3386eaccc38ce1bab330e3386eaccc38ce1bab330e3386eaccc38ce1bab330e3386eaccc38ce1bab00000000000cc38ce1bab330e3386eac0000000000330e3386eaccc38ce1bab330e3386eaccc38ce1bab330e3386eac),packedWord(17,42,288251622753214814,0x14b7d98c08252df66302094b7d98c08252df66302094b7d98c08252df66302094b7d98c08252df66302080000000000b1a65072f154b7d98c08200000000002c69941cbc552df66302094b7d98c08252df66302094b7d98c082),packedWord(17,42,288251622753214815,0x14b7d98c08252df66302094b7d98c08252df66302094b7d98c08252df66302094b7d98c08252df66302080000000000b1a65072f154b7d98c08200000000002c69941cbc552df66302094b7d98c08252df66302094b7d98c082)⟩,⟨packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0)⟩,packedWord(17,0,288230376151711744,0x0),packedWord(17,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q63xLeafValid : q63xLeaf.Valid 17 := ⟨⟨⟨q63xRead2Ok,q63xRead4Ok⟩,⟨q63xRead5Ok,q63xRead6Ok⟩,⟨q63xRead8Ok,q63xRead9Ok⟩,⟨q63xRead11Ok,q63xRead13Ok⟩,⟨⟨q63xRead15Ok,⟨q63xRead17Ok,q63xRead18Ok⟩⟩,⟨q63xRead20Ok,⟨q63xRead22Ok,q63xRead23Ok⟩⟩⟩,⟨q63xRead25Ok,q63xRead27Ok⟩,⟨q63xRead29Ok,q63xRead31Ok⟩⟩,⟨⟨q63xRead33Ok,(by intro t ht; cases ht)⟩,⟨⟨q63xRead35Ok,q63xRead37Ok⟩,⟨q63xRead39Ok,q63xRead40Ok⟩,q63xRead41Ok,q63xRead42Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q63xCheck : Wide.direct q63xLeaf 17 pMidFive .post q63xInput = true := by decide +kernel
theorem q63xDone  : Solved pMidFive .post 1 17 q63xInput := Wide.direct_correct q63xLeafValid q63xCheck
end FreeOrder.FullInfo.Packed.GenFivePost
