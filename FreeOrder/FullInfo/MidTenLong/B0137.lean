import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page22
import FreeOrder.FullInfo.AuxGrid.Page23
import FreeOrder.FullInfo.AuxGrid.Page31
import FreeOrder.FullInfo.AuxGrid.Page33
import FreeOrder.FullInfo.AuxGrid.Page34
import FreeOrder.FullInfo.AuxGrid.Page36
import FreeOrder.FullInfo.AuxGrid.Page37
import FreeOrder.FullInfo.AuxGrid.Page39
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile63488
import FreeOrder.FullInfo.HighGrid.Tile64000
import FreeOrder.FullInfo.HighGrid.Tile66048
import FreeOrder.FullInfo.HighGrid.Tile67072
import FreeOrder.FullInfo.HighGrid.Tile68096
import FreeOrder.FullInfo.HighGrid.Tile70144
import FreeOrder.FullInfo.HighGrid.Tile73216
import FreeOrder.FullInfo.HighGrid.Tile76288
import FreeOrder.FullInfo.HighGrid.Tile79360
import FreeOrder.FullInfo.HighGrid.Tile82432
import FreeOrder.FullInfo.HighGrid.Tile88576
import FreeOrder.FullInfo.HighGrid.Tile94720
import FreeOrder.FullInfo.HighGrid.Tile98304
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page13
import FreeOrder.FullInfo.PriceGrid.Page17
import FreeOrder.FullInfo.PriceGrid.Page18
import FreeOrder.FullInfo.PriceGrid.Page19
import FreeOrder.FullInfo.PriceGrid.Page20
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.PriceGrid.Page30
import FreeOrder.FullInfo.PriceGrid.Page31
import FreeOrder.FullInfo.PriceGrid.Page32
import FreeOrder.FullInfo.PriceGrid.Page33
import FreeOrder.FullInfo.PriceGrid.Page34
import FreeOrder.FullInfo.PriceGrid.Page35
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.PriceGrid.Page37
import FreeOrder.FullInfo.PriceGrid.Page38
import FreeOrder.FullInfo.PriceGrid.Page39
import FreeOrder.FullInfo.PriceGrid.Page40
import FreeOrder.FullInfo.PriceGrid.Page41
import FreeOrder.FullInfo.PriceGrid.Page42
import FreeOrder.FullInfo.PriceGrid.Page43
import FreeOrder.FullInfo.PriceGrid.Page44
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.PriceGrid.Page46
import FreeOrder.FullInfo.PriceGrid.Page47
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.MidTenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidTenLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q137xRead1 : Source := ((((Grid.page89088.discount.append 512 Grid.page92160.discount).append 1024 (Grid.page95232.discount.append 512 Grid.page64512.discount)).append 2048 ((Grid.page67584.discount.append 512 Grid.page70656.discount).append 1024 (Grid.page73728.discount.append 512 Grid.page76800.discount))).append 4096 (((Grid.page79872.discount.append 512 Grid.page61440.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page49152.discount)).append 2048 Grid.page0.discount))
private theorem q137xRead1Ok : q137xRead1.Valid 6656 Sample.v := ((((Grid.verified89088.1.append Grid.verified92160.1).append (Grid.verified95232.1.append Grid.verified64512.1)).append ((Grid.verified67584.1.append Grid.verified70656.1).append (Grid.verified73728.1.append Grid.verified76800.1))).append (((Grid.verified79872.1.append Grid.verified61440.1).append (Grid.verified86016.1.append Grid.verified49152.1)).append Grid.verified0.1))
private def q137xRead2 : Source := (q137xRead1.block 22 0x180016000c00160014000c0012000200140010000c000800120010000e000c000a0008000600040002000000)
private theorem q137xRead2Ok : q137xRead2.Valid 22 Sample.v := (q137xRead1Ok.block (m:=22) (code:=0x180016000c00160014000c0012000200140010000c000800120010000e000c000a0008000600040002000000) (by decide +kernel))
private def q137xRead3 : Source := ((((Grid.page92160.discount.append 512 Grid.page95232.discount).append 1024 (Grid.page98304.discount.append 512 Grid.page67584.discount)).append 2048 ((Grid.page70656.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page76800.discount.append 512 Grid.page79872.discount))).append 4096 (Grid.page82944.discount.append 512 Grid.page86016.discount))
private theorem q137xRead3Ok : q137xRead3.Valid 5120 Sample.v := ((((Grid.verified92160.1.append Grid.verified95232.1).append (Grid.verified98304.1.append Grid.verified67584.1)).append ((Grid.verified70656.1.append Grid.verified73728.1).append (Grid.verified76800.1.append Grid.verified79872.1))).append (Grid.verified82944.1.append Grid.verified86016.1))
private def q137xRead4 : Source := (q137xRead3.block 22 0x400040004000a00040012000a000400000012000e000a00060010000e000c000a0008000600040002000000)
private theorem q137xRead4Ok : q137xRead4.Valid 22 Sample.v := (q137xRead3Ok.block (m:=22) (code:=0x400040004000a00040012000a000400000012000e000a00060010000e000c000a0008000600040002000000) (by decide +kernel))
private def q137xRead5 : Source := (Grid.page0.discount.pull 22 0x1349a4d269349a4d269349a4d269349a4d269349a4d26934)
private theorem q137xRead5Ok : q137xRead5.Valid 22 Sample.v :=
  (Grid.verified0.1.pullFull 22 0x1349a4d269349a4d269349a4d269349a4d269349a4d26934)
private def q137xRead6 : Source := (Grid.page0.discount.pull 22 0x3359acd66b359acd66b359acd66b359acd66b359acd66b35)
private theorem q137xRead6Ok : q137xRead6.Valid 22 Sample.v :=
  (Grid.verified0.1.pullFull 22 0x3359acd66b359acd66b359acd66b359acd66b359acd66b35)
private def q137xRead7 : Source := ((Grid.page3072.discount.pull 21 0xe070381c0e070381c0e070381c0e070381c0e070381c0e0).append 21 (Grid.page0.discount.slice 0 1))
private theorem q137xRead7Ok : q137xRead7.Valid 22 Sample.v :=
  ((Grid.verified3072.1.pullFull 21 0xe070381c0e070381c0e070381c0e070381c0e070381c0e0).append (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q137xRead8 : Source := ((Grid.page3072.discount.pull 21 0xe170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e1).append 21 (Grid.page0.discount.slice 1 1))
private theorem q137xRead8Ok : q137xRead8.Valid 22 Sample.v :=
  ((Grid.verified3072.1.pullFull 21 0xe170b85c2e170b85c2e170b85c2e170b85c2e170b85c2e1).append (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)))
private def q137xRead9 : Source := (((Grid.page25088.discount.slice 116 1).append 1 (Grid.page25600.discount.slice 481 1)).append 2 ((Grid.page26624.discount.slice 335 1).append 1 (Grid.page0.discount.pull 19 0x1c0e070381c0e0)))
private theorem q137xRead9Ok : q137xRead9.Valid 22 Sample.v :=
  (((Grid.verified25088.1.slice (i:=116) (m:=1) (by decide +kernel)).append (Grid.verified25600.1.slice (i:=481) (m:=1) (by decide +kernel))).append ((Grid.verified26624.1.slice (i:=335) (m:=1) (by decide +kernel)).append (Grid.verified0.1.pullFull 19 0x1c0e070381c0e0)))
private def q137xRead10 : Source := ((((Grid.page69120.discount.append 512 Grid.page71680.discount).append 1024 (Grid.page73728.discount.append 512 Grid.page34816.discount)).append 2048 ((Grid.page36352.discount.append 512 Grid.page37888.discount).append 1024 (Grid.page39424.discount.append 512 Grid.page40960.discount))).append 4096 (((Grid.page42496.discount.append 512 Grid.page66560.discount).append 1024 (Grid.page72704.discount.append 512 Grid.page78848.discount)).append 2048 ((Grid.page84992.discount.append 512 Grid.page91136.discount).append 1024 Grid.page97280.discount)))
private theorem q137xRead10Ok : q137xRead10.Valid 7680 Sample.v := ((((Grid.verified69120.1.append Grid.verified71680.1).append (Grid.verified73728.1.append Grid.verified34816.1)).append ((Grid.verified36352.1.append Grid.verified37888.1).append (Grid.verified39424.1.append Grid.verified40960.1))).append (((Grid.verified42496.1.append Grid.verified66560.1).append (Grid.verified72704.1.append Grid.verified78848.1)).append ((Grid.verified84992.1.append Grid.verified91136.1).append Grid.verified97280.1)))
private def q137xRead11 : Source := (q137xRead10.block 22 0x1dc21dc21dc215c21dc219c215c21dc21bc219c217c215c213c211510f510d510b5109510751058902890189)
private theorem q137xRead11Ok : q137xRead11.Valid 22 Sample.v := (q137xRead10Ok.block (m:=22) (code:=0x1dc21dc21dc215c21dc219c215c21dc21bc219c217c215c213c211510f510d510b5109510751058902890189) (by decide +kernel))
private def q137xRead12 : Source := ((((Grid.aux22528.phi.append 256 Grid.aux23296.phi).append 512 (Grid.aux24064.phi.append 256 Grid.aux32256.phi)).append 1024 ((Grid.aux33792.phi.append 256 Grid.aux35328.phi).append 512 (Grid.aux36864.phi.append 256 Grid.aux38400.phi))).append 2048 (Grid.aux39936.phi.append 256 Grid.aux512.phi))
private theorem q137xRead12Ok : q137xRead12.Valid 2560 Sample.phi := ((((Grid.certified22528.phi.append Grid.certified23296.phi).append (Grid.certified24064.phi.append Grid.certified32256.phi)).append ((Grid.certified33792.phi.append Grid.certified35328.phi).append (Grid.certified36864.phi.append Grid.certified38400.phi))).append (Grid.certified39936.phi.append Grid.certified512.phi))
private def q137xRead13 : Source := (q137xRead12.block 22 0x93d093d093d093d093d093d093d093d093d093d093d093d093d08ae07ae06ae05ae04ae03ae027601760076)
private theorem q137xRead13Ok : q137xRead13.Valid 22 Sample.phi := (q137xRead12Ok.block (m:=22) (code:=0x93d093d093d093d093d093d093d093d093d093d093d093d093d08ae07ae06ae05ae04ae03ae027601760076) (by decide +kernel))
private def q137xRead14 : Source := ((((Grid.aux22528.dphi.append 256 Grid.aux23296.dphi).append 512 (Grid.aux24064.dphi.append 256 Grid.aux32256.dphi)).append 1024 ((Grid.aux33792.dphi.append 256 Grid.aux35328.dphi).append 512 (Grid.aux36864.dphi.append 256 Grid.aux38400.dphi))).append 2048 (Grid.aux39936.dphi.append 256 Grid.aux512.dphi))
private theorem q137xRead14Ok : q137xRead14.Valid 2560 Sample.dphi := ((((Grid.certified22528.dphi.append Grid.certified23296.dphi).append (Grid.certified24064.dphi.append Grid.certified32256.dphi)).append ((Grid.certified33792.dphi.append Grid.certified35328.dphi).append (Grid.certified36864.dphi.append Grid.certified38400.dphi))).append (Grid.certified39936.dphi.append Grid.certified512.dphi))
private def q137xRead15 : Source := (q137xRead14.block 22 0x93d093d093d093d093d093d093d093d093d093d093d093d093d08ae07ae06ae05ae04ae03ae027601760076)
private theorem q137xRead15Ok : q137xRead15.Valid 22 Sample.dphi := (q137xRead14Ok.block (m:=22) (code:=0x93d093d093d093d093d093d093d093d093d093d093d093d093d08ae07ae06ae05ae04ae03ae027601760076) (by decide +kernel))
private def q137xRead16 : Source := (q137xRead14.block 22 0x93e093e093e093e093e093e093e093e093e093e093e093e093e08af07af06af05af04af03af027701770077)
private theorem q137xRead16Ok : q137xRead16.Valid 22 Sample.dphi := (q137xRead14Ok.block (m:=22) (code:=0x93e093e093e093e093e093e093e093e093e093e093e093e093e08af07af06af05af04af03af027701770077) (by decide +kernel))
private def q137xRead17 : Source := ((((Grid.aux63744.phi.append 256 Grid.aux66048.phi).append 512 (Grid.aux68096.phi.append 256 Grid.aux64256.phi)).append 1024 ((Grid.aux67328.phi.append 256 Grid.aux70400.phi).append 512 (Grid.aux73472.phi.append 256 Grid.aux76544.phi))).append 2048 (((Grid.aux79616.phi.append 256 Grid.aux82688.phi).append 512 (Grid.aux88832.phi.append 256 Grid.aux94976.phi)).append 1024 Grid.aux98304.phi))
private theorem q137xRead17Ok : q137xRead17.Valid 3328 Sample.phi := ((((Grid.certified63744.phi.append Grid.certified66048.phi).append (Grid.certified68096.phi.append Grid.certified64256.phi)).append ((Grid.certified67328.phi.append Grid.certified70400.phi).append (Grid.certified73472.phi.append Grid.certified76544.phi))).append (((Grid.certified79616.phi.append Grid.certified82688.phi).append (Grid.certified88832.phi.append Grid.certified94976.phi)).append Grid.certified98304.phi))
private def q137xRead18 : Source := (q137xRead17.block 22 0xc000b200b2005200b20092005200b200a20092007200520032008200720062005200420032002b0011e008b)
private theorem q137xRead18Ok : q137xRead18.Valid 22 Sample.phi := (q137xRead17Ok.block (m:=22) (code:=0xc000b200b2005200b20092005200b200a20092007200520032008200720062005200420032002b0011e008b) (by decide +kernel))
private def q137xRead19 : Source := ((((Grid.aux63744.dphi.append 256 Grid.aux66048.dphi).append 512 (Grid.aux68096.dphi.append 256 Grid.aux64256.dphi)).append 1024 ((Grid.aux67328.dphi.append 256 Grid.aux70400.dphi).append 512 (Grid.aux73472.dphi.append 256 Grid.aux76544.dphi))).append 2048 (((Grid.aux79616.dphi.append 256 Grid.aux82688.dphi).append 512 (Grid.aux88832.dphi.append 256 Grid.aux94976.dphi)).append 1024 Grid.aux98304.dphi))
private theorem q137xRead19Ok : q137xRead19.Valid 3328 Sample.dphi := ((((Grid.certified63744.dphi.append Grid.certified66048.dphi).append (Grid.certified68096.dphi.append Grid.certified64256.dphi)).append ((Grid.certified67328.dphi.append Grid.certified70400.dphi).append (Grid.certified73472.dphi.append Grid.certified76544.dphi))).append (((Grid.certified79616.dphi.append Grid.certified82688.dphi).append (Grid.certified88832.dphi.append Grid.certified94976.dphi)).append Grid.certified98304.dphi))
private def q137xRead20 : Source := (q137xRead19.block 22 0xc000b200b2005200b20092005200b200a20092007200520032008200720062005200420032002b0011e008b)
private theorem q137xRead20Ok : q137xRead20.Valid 22 Sample.dphi := (q137xRead19Ok.block (m:=22) (code:=0xc000b200b2005200b20092005200b200a20092007200520032008200720062005200420032002b0011e008b) (by decide +kernel))
private def q137xRead21 : Source := (q137xRead19.block 22 0xc010b210b2105210b21092105210b210a21092107210521032108210721062105210421032102b1011f008c)
private theorem q137xRead21Ok : q137xRead21.Valid 22 Sample.dphi := (q137xRead19Ok.block (m:=22) (code:=0xc010b210b2105210b21092105210b210a21092107210521032108210721062105210421032102b1011f008c) (by decide +kernel))
private def q137xRead22 : Source := ((((Grid.aux22528.sinc.append 256 Grid.aux23296.sinc).append 512 (Grid.aux24064.sinc.append 256 Grid.aux32256.sinc)).append 1024 ((Grid.aux33792.sinc.append 256 Grid.aux35328.sinc).append 512 (Grid.aux36864.sinc.append 256 Grid.aux38400.sinc))).append 2048 (Grid.aux39936.sinc.append 256 Grid.aux512.sinc))
private theorem q137xRead22Ok : q137xRead22.Valid 2560 Sample.sinc := ((((Grid.certified22528.sinc.append Grid.certified23296.sinc).append (Grid.certified24064.sinc.append Grid.certified32256.sinc)).append ((Grid.certified33792.sinc.append Grid.certified35328.sinc).append (Grid.certified36864.sinc.append Grid.certified38400.sinc))).append (Grid.certified39936.sinc.append Grid.certified512.sinc))
private def q137xRead23 : Source := (q137xRead22.block 22 0x93d093d093d093d093d093d093d093d093d093d093d093d093d08ae07ae06ae05ae04ae03ae027601760076)
private theorem q137xRead23Ok : q137xRead23.Valid 22 Sample.sinc := (q137xRead22Ok.block (m:=22) (code:=0x93d093d093d093d093d093d093d093d093d093d093d093d093d08ae07ae06ae05ae04ae03ae027601760076) (by decide +kernel))
private def q137xRead24 : Source := ((((Grid.aux63744.sinc.append 256 Grid.aux66048.sinc).append 512 (Grid.aux68096.sinc.append 256 Grid.aux64256.sinc)).append 1024 ((Grid.aux67328.sinc.append 256 Grid.aux70400.sinc).append 512 (Grid.aux73472.sinc.append 256 Grid.aux76544.sinc))).append 2048 (((Grid.aux79616.sinc.append 256 Grid.aux82688.sinc).append 512 (Grid.aux88832.sinc.append 256 Grid.aux94976.sinc)).append 1024 Grid.aux98304.sinc))
private theorem q137xRead24Ok : q137xRead24.Valid 3328 Sample.sinc := ((((Grid.certified63744.sinc.append Grid.certified66048.sinc).append (Grid.certified68096.sinc.append Grid.certified64256.sinc)).append ((Grid.certified67328.sinc.append Grid.certified70400.sinc).append (Grid.certified73472.sinc.append Grid.certified76544.sinc))).append (((Grid.certified79616.sinc.append Grid.certified82688.sinc).append (Grid.certified88832.sinc.append Grid.certified94976.sinc)).append Grid.certified98304.sinc))
private def q137xRead25 : Source := (q137xRead24.block 22 0xc010b210b2105210b21092105210b210a21092107210521032108210721062105210421032102b1011f008c)
private theorem q137xRead25Ok : q137xRead25.Valid 22 Sample.sinc := (q137xRead24Ok.block (m:=22) (code:=0xc010b210b2105210b21092105210b210a21092107210521032108210721062105210421032102b1011f008c) (by decide +kernel))
private def q137xRead26 : Source := ((((Grid.aux22528.th.append 256 Grid.aux23296.th).append 512 (Grid.aux24064.th.append 256 Grid.aux32256.th)).append 1024 ((Grid.aux33792.th.append 256 Grid.aux35328.th).append 512 (Grid.aux36864.th.append 256 Grid.aux38400.th))).append 2048 (Grid.aux39936.th.append 256 Grid.aux512.th))
private theorem q137xRead26Ok : q137xRead26.Valid 2560 Sample.th := ((((Grid.certified22528.th.append Grid.certified23296.th).append (Grid.certified24064.th.append Grid.certified32256.th)).append ((Grid.certified33792.th.append Grid.certified35328.th).append (Grid.certified36864.th.append Grid.certified38400.th))).append (Grid.certified39936.th.append Grid.certified512.th))
private def q137xRead27 : Source := (q137xRead26.block 22 0x93d093d093d093d093d093d093d093d093d093d093d093d093d08ae07ae06ae05ae04ae03ae027601760076)
private theorem q137xRead27Ok : q137xRead27.Valid 22 Sample.th := (q137xRead26Ok.block (m:=22) (code:=0x93d093d093d093d093d093d093d093d093d093d093d093d093d08ae07ae06ae05ae04ae03ae027601760076) (by decide +kernel))
private def q137xRead28 : Source := ((((Grid.aux63744.th.append 256 Grid.aux66048.th).append 512 (Grid.aux68096.th.append 256 Grid.aux64256.th)).append 1024 ((Grid.aux67328.th.append 256 Grid.aux70400.th).append 512 (Grid.aux73472.th.append 256 Grid.aux76544.th))).append 2048 (((Grid.aux79616.th.append 256 Grid.aux82688.th).append 512 (Grid.aux88832.th.append 256 Grid.aux94976.th)).append 1024 Grid.aux98304.th))
private theorem q137xRead28Ok : q137xRead28.Valid 3328 Sample.th := ((((Grid.certified63744.th.append Grid.certified66048.th).append (Grid.certified68096.th.append Grid.certified64256.th)).append ((Grid.certified67328.th.append Grid.certified70400.th).append (Grid.certified73472.th.append Grid.certified76544.th))).append (((Grid.certified79616.th.append Grid.certified82688.th).append (Grid.certified88832.th.append Grid.certified94976.th)).append Grid.certified98304.th))
private def q137xRead29 : Source := (q137xRead28.block 22 0xc010b210b2105210b21092105210b210a21092107210521032108210721062105210421032102b1011f008c)
private theorem q137xRead29Ok : q137xRead29.Valid 22 Sample.th := (q137xRead28Ok.block (m:=22) (code:=0xc010b210b2105210b21092105210b210a21092107210521032108210721062105210421032102b1011f008c) (by decide +kernel))
def q137xInput : Cubes := ⟨⟨⟨packedWord(22,45,288230376151711744,0xc000000000090000000000300000000002a000000000120000000000780000000005a0000000002a00000000013800000000090000000000420000000001e0000000001380000000009600000000048000000000228000000001080000000007e0000000005d0000000002d00000000015c000000000),true⟩,⟨packedWord(22,43,288248518093570048,0x3c00000000078000000000f000000000060000000003c0000000004800000000030000000001e0000000003000000000048000000000600000000006000000000000000000003c0000000006000000000090000000000c0000000000c00000000000000000001e0000000003600000000060000000000),true⟩⟩,⟨⟨packedWord(22,0,288230530083339632,0x0),true⟩,⟨packedWord(22,0,288230596054037300,0x0),true⟩⟩,⟨⟨packedWord(22,47,288231475663339520,0x44f2924925d08489b6db701afe5c92492929e74b6db6e43ba3bb6db6ec46f1c00000202a4ae492495413ea5b6db737267ddb6db78d),true⟩,⟨packedWord(22,54,288316119651675930,0xba48112492439805d72000001ae015eca49249898057b292492626015eca49249898057b29249262600b35c924927d0057b292492626015eca4924989804244db6db80d0109136db6e03402cd7249249f400b35c924927d003ce96db6dc8700de3800000404032329249257b00b35c924927d00277bb6db6e6e00888124924ba00055b6db6db86000ab6db6db70c0000000000000),true⟩⟩,⟨⟨packedWord(22,40,288230376151711744,0x3000000000300000000030000000003000000000300000004cc00000000030000000003000000003d000000003d00000004cc00000004cc800000004080000000898000000122800000026680000005148000000ac1800000000180000000038000000006),true⟩,⟨packedWord(22,0,288231475663339520,0x0),true⟩⟩⟩
def q137xContract : ContractData := ⟨⟨q137xRead2,q137xRead4⟩,⟨⟨packedWord(22,37,288230376151711744,0x13400000009a00000004d000000026800000013400000009a00000004d000000026800000013400000009a00000004d000000026800000013400000009a00000004d000000026800000013400000009a00000004d00000002680000001340000000),true⟩,⟨q137xRead5,q137xRead6⟩⟩,⟨⟨packedWord(22,40,288230376151711744,0xce00000000ce00000000ce00000000ce00000000ce00000000ce00000000ce00000000ce00000000ce00000000ce00000000ce00000000ce00000000ce00000000ce00000000ce00000000ce00000000ce00000000ce00000000ce00000000ce00000000ce00000000),true⟩,⟨q137xRead7,q137xRead8⟩⟩,⟨packedWord(22,0,288235873709850604,0x0),packedWord(22,0,288238229806195891,0x0)⟩,⟨q137xRead9,q137xRead11⟩,⟨⟨q137xRead13,⟨q137xRead15,q137xRead16⟩⟩,⟨q137xRead18,⟨q137xRead20,q137xRead21⟩⟩⟩,⟨q137xRead23,q137xRead25⟩,⟨q137xRead27,q137xRead29⟩,⟨⟨packedWord(22,16,288231475663339520,0x38b07820fe521a6473c96cf000000000000),packedWord(22,44,288231475663339520,0x8a6e78259778a6e78259778a6e78259778a6e78259778a6e78259778a6e7825977000002030f800000316a6a000004bdb37)⟩,⟨packedWord(22,37,288233124930781167,0x117ee23c0a8bf711e0545fb88f02a2fdc4781517ee23c0a8bf711e055cce19268edf6c1263d6b5d9e032),packedWord(22,42,288234450968077253,0xdbf5136fef36fd44dbfbcdbf5136fef36fd44ba79fdbf5136fef36fd44da63adbf512e9e7f6fd44dbfbcdbf5136ec9f6fd44da63adbf5135249f6fd44ba79fdbf511161a76fc6da2773dbf02eda5176fb7d3e31bdbeab7d6a3b6f9806279fdbdf268e5d4000028b85d0000062daac0000000000)⟩,⟨packedWord(22,33,288230382565529572,0xd432fe806a197f425d2378c01a865fd04805a15f4ba46f180350cbfa05138cae84805a15f363c9cda25d2378c1948eab92598b782d363c9cda203f019912e91bc60af9e6c266523aae4e5049b17b5c5ec967ca179832),packedWord(22,40,288230391870800004,0xfc5711bf7cfc5711bf7cfc5711bf7cfc5711bf7cfc5711bf7cfc5711bf7cfc5711bf7cfc5711bf7cfc5711bf7cfc5711bf7cfc5711bf7cfc5711bf7cfc5711bf7c000000000000254eb6de004db5912e00799b5f4e00a9798a8100dde07c670269270aeb029c20ad5a02d28f6b92)⟩,⟨packedWord(22,40,288230376151711744,0xed67a4fc8ded67acf920ed67b93baf),true⟩,⟨packedWord(22,43,288234489166488364,0x2c14458e300d5a7ea618f4ab4fd4c31e905b922b3226ad3f530c7a4beba4af13e82dc9159913569fa9863d286fab44bbc4beba4af13e8d8fdb4fa0705b922b3225debbd510510067188bc5d00c8ff0718e018627bb7f402f0e7b661805a133daea00aa70abfb6006520eae28006d07e4cc80000000000),true⟩⟩⟩
theorem q137xContractValid : q137xContract.Valid 22 := ⟨⟨q137xRead2Ok,q137xRead4Ok⟩,⟨q137xRead5Ok,q137xRead6Ok⟩,⟨q137xRead7Ok,q137xRead8Ok⟩,⟨q137xRead9Ok,q137xRead11Ok⟩,⟨⟨q137xRead13Ok,⟨q137xRead15Ok,q137xRead16Ok⟩⟩,⟨q137xRead18Ok,⟨q137xRead20Ok,q137xRead21Ok⟩⟩⟩,⟨q137xRead23Ok,q137xRead25Ok⟩,⟨q137xRead27Ok,q137xRead29Ok⟩⟩
def q137xLeft : Cubes := ⟨⟨⟨packedWord(22,45,288230376151711744,0xc000000000090000000000300000000002a000000000120000000000780000000005a0000000002a00000000013800000000090000000000420000000001e0000000001380000000009600000000048000000000228000000001080000000007e0000000005d0000000002d00000000015c000000000),true⟩,⟨packedWord(22,44,288243570291245056,0x600000000009000000000030000000000a80000000007800000000048000000000b40000000009c000000000840000000006c000000000540000000003c0000000007e00000000072000000000660000000005a0000000004e00000000042000000000ba000000000ae000000000a2000000000),true⟩⟩,⟨⟨packedWord(22,0,288230530083339632,0x0),true⟩,⟨packedWord(22,0,288230596054037300,0x0),true⟩⟩,⟨⟨packedWord(22,47,288231475663339520,0x44f2924925d08489b6db701afe5c92492929e74b6db6e43ba3bb6db6ec46f1c00000202a4ae492495413ea5b6db737267ddb6db78d),true⟩,⟨packedWord(22,47,288316119651675930,0x2eb9000000d757b292492626af6524924c4cb35c924927d2bd9492493134244db6db80d59ae492493e95eca4924989a67ddb6db78d4244db6db80d6f1c00000202b35c924927d1110249249743ce96db6dc876f1c00000202c8ca492495ed66b924924fa277bb6db6e6e4440924925d0156db6db6e18156db6db6e1800000000000),true⟩⟩,⟨⟨packedWord(22,40,288230376151711747,0x4c90000000000000000003a00000004c90000000000000000000a000000003a000000010f00000004c90000001580800000003d8000000086800000011f800000026380000005118000000abe7ffffffffe80000000008000000003),true⟩,⟨packedWord(22,0,288231475663339520,0x0),true⟩⟩⟩
def q137xRight : Cubes := ⟨⟨⟨packedWord(22,44,288243570291245056,0x600000000009000000000030000000000a80000000007800000000048000000000b40000000009c000000000840000000006c000000000540000000003c0000000007e00000000072000000000660000000005a0000000004e00000000042000000000ba000000000ae000000000a2000000000),true⟩,⟨packedWord(22,43,288248518093570048,0x3c00000000078000000000f000000000060000000003c0000000004800000000030000000001e0000000003000000000048000000000600000000006000000000000000000003c0000000006000000000090000000000c0000000000c00000000000000000001e0000000003600000000060000000000),true⟩⟩,⟨⟨packedWord(22,0,288230530083339632,0x0),true⟩,⟨packedWord(22,0,288230596054037300,0x0),true⟩⟩,⟨⟨packedWord(22,47,288231475663339520,0x44f2924925d08489b6db701afe5c92492929e74b6db6e43ba3bb6db6ec46f1c00000202a4ae492495413ea5b6db737267ddb6db78d),true⟩,⟨packedWord(22,47,288316119651675930,0x2eb9000000d757b292492626af6524924c4cb35c924927d2bd9492493134244db6db80d59ae492493e95eca4924989a67ddb6db78d4244db6db80d6f1c00000202b35c924927d1110249249743ce96db6dc876f1c00000202c8ca492495ed66b924924fa277bb6db6e6e4440924925d0156db6db6e18156db6db6e1800000000000),true⟩⟩,⟨⟨packedWord(22,40,288230376151711747,0x4c90000000000000000003a00000004c90000000000000000000a000000003a000000010f00000004c90000001580800000003d8000000086800000011f800000026380000005118000000abe7ffffffffe80000000008000000003),true⟩,⟨packedWord(22,0,288231475663339520,0x0),true⟩⟩⟩
theorem q137xCheck : Wide.branchTo q137xContract 22 .long q137xInput .r ⟨packedWord(22,40,288230918857861108,0x8025e640278018a3103f8018a3103f7f8e9d61f78018a3103f7fdde09ec87f8e9d61f78018a3103f7ffd49dab37fdde09ec87fb96d06737f8e9d61f77f5b9eea5e00b846100300aecf2f3f00a48dc8e70099675d01008d3c9606007fe82135001b0295ea000df419c00000000000),true⟩ ⟨packedWord(22,0,288230847370980803,0x0),true⟩ q137xLeft q137xRight = true := by decide +kernel
theorem q137xDone : Links .long 22 q137xInput q137xLeft q137xRight := Links.wide q137xContractValid q137xCheck
end FreeOrder.FullInfo.Packed.GenMidTenLong
