import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page08
import FreeOrder.FullInfo.AuxGrid.Page09
import FreeOrder.FullInfo.AuxGrid.Page12
import FreeOrder.FullInfo.AuxGrid.Page15
import FreeOrder.FullInfo.AuxGrid.Page18
import FreeOrder.FullInfo.AuxGrid.Page20
import FreeOrder.FullInfo.AuxGrid.Page21
import FreeOrder.FullInfo.AuxGrid.Page23
import FreeOrder.FullInfo.AuxGrid.Page24
import FreeOrder.FullInfo.AuxGrid.Page30
import FreeOrder.FullInfo.AuxGrid.Page31
import FreeOrder.FullInfo.AuxGrid.Page36
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page13
import FreeOrder.FullInfo.PriceGrid.Page15
import FreeOrder.FullInfo.PriceGrid.Page17
import FreeOrder.FullInfo.PriceGrid.Page18
import FreeOrder.FullInfo.PriceGrid.Page21
import FreeOrder.FullInfo.MidFivePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFiveLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q614xRead1 : Source := (((Grid.page12288.discount.append 512 Grid.page15360.discount).append 1024 (Grid.page27648.discount.append 512 Grid.page30720.discount)).append 2048 ((Grid.page24576.discount.append 512 Grid.page18432.discount).append 1024 Grid.page36864.discount))
private theorem q614xRead1Ok : q614xRead1.Valid 3584 Sample.v := (((Grid.verified12288.1.append Grid.verified15360.1).append (Grid.verified27648.1.append Grid.verified30720.1)).append ((Grid.verified24576.1.append Grid.verified18432.1).append Grid.verified36864.1))
private def q614xRead2 : Source := (q614xRead1.block 8 0xc000a00060008000600040002000000)
private theorem q614xRead2Ok : q614xRead2.Valid 8 Sample.v := (q614xRead1Ok.block (m:=8) (code:=0xc000a00060008000600040002000000) (by decide +kernel))
private def q614xRead3 : Source := (((Grid.page15360.discount.append 512 Grid.page18432.discount).append 1024 (Grid.page30720.discount.append 512 Grid.page36864.discount)).append 2048 ((Grid.page27648.discount.append 512 Grid.page24576.discount).append 1024 Grid.page43008.discount))
private theorem q614xRead3Ok : q614xRead3.Valid 3584 Sample.v := (((Grid.verified15360.1.append Grid.verified18432.1).append (Grid.verified30720.1.append Grid.verified36864.1)).append ((Grid.verified27648.1.append Grid.verified24576.1).append Grid.verified43008.1))
private def q614xRead4 : Source := (q614xRead3.block 8 0xc000a00060008000600040002000000)
private theorem q614xRead4Ok : q614xRead4.Valid 8 Sample.v := (q614xRead3Ok.block (m:=8) (code:=0xc000a00060008000600040002000000) (by decide +kernel))
private def q614xRead5 : Source := (Grid.page0.discount.pull 8 0x2b95cae572b95cac52)
private theorem q614xRead5Ok : q614xRead5.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x2b95cae572b95cac52)
private def q614xRead6 : Source := (Grid.page0.discount.pull 8 0x2c160b0582c160ae53)
private theorem q614xRead6Ok : q614xRead6.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x2c160b0582c160ae53)
private def q614xRead7 : Source := (Grid.page5632.discount.pull 8 0x9a4be69339a4d23ed9)
private theorem q614xRead7Ok : q614xRead7.Valid 8 Sample.v :=
  (Grid.verified5632.1.pullFull 8 0x9a4be69339a4d23ed9)
private def q614xRead8 : Source := (Grid.page5632.discount.pull 8 0x9acc26b349acd640da)
private theorem q614xRead8Ok : q614xRead8.Valid 8 Sample.v :=
  (Grid.verified5632.1.pullFull 8 0x9acc26b349acd640da)
private def q614xRead9 : Source := (((Grid.page2560.discount.pull 3 0x4d23ed9).append 3 (Grid.page9216.discount.slice 160 1)).append 4 ((Grid.page2560.discount.slice 307 1).append 1 (Grid.page0.discount.pull 3 0x0)))
private theorem q614xRead9Ok : q614xRead9.Valid 8 Sample.v :=
  (((Grid.verified2560.1.pullFull 3 0x4d23ed9).append (Grid.verified9216.1.slice (i:=160) (m:=1) (by decide +kernel))).append ((Grid.verified2560.1.slice (i:=307) (m:=1) (by decide +kernel)).append (Grid.verified0.1.pullFull 3 0x0)))
private def q614xRead10 : Source := (((Grid.page6656.discount.append 512 Grid.page9728.discount).append 1024 (Grid.page14336.discount.append 512 Grid.page36352.discount)).append 2048 ((Grid.page11264.discount.append 512 Grid.page12288.discount).append 1024 (Grid.page8192.discount.append 512 Grid.page10240.discount)))
private theorem q614xRead10Ok : q614xRead10.Valid 4096 Sample.v := (((Grid.verified6656.1.append Grid.verified9728.1).append (Grid.verified14336.1.append Grid.verified36352.1)).append ((Grid.verified11264.1.append Grid.verified12288.1).append (Grid.verified8192.1.append Grid.verified10240.1)))
private def q614xRead11 : Source := (q614xRead10.block 8 0xf560c550ad508550753045503d401d4)
private theorem q614xRead11Ok : q614xRead11.Valid 8 Sample.v := (q614xRead10Ok.block (m:=8) (code:=0xf560c550ad508550753045503d401d4) (by decide +kernel))
private def q614xRead12 : Source := (((Grid.aux8192.phi.append 256 Grid.aux16128.phi).append 512 (Grid.aux0.phi.append 256 Grid.aux24320.phi)).append 1024 Grid.aux32256.phi)
private theorem q614xRead12Ok : q614xRead12.Valid 1280 Sample.phi := (((Grid.certified8192.phi.append Grid.certified16128.phi).append (Grid.certified0.phi.append Grid.certified24320.phi)).append Grid.certified32256.phi)
private def q614xRead13 : Source := (q614xRead12.block 8 0x4a901aa032a01aa02ac01aa002b002b)
private theorem q614xRead13Ok : q614xRead13.Valid 8 Sample.phi := (q614xRead12Ok.block (m:=8) (code:=0x4a901aa032a01aa02ac01aa002b002b) (by decide +kernel))
private def q614xRead14 : Source := (((Grid.aux8192.dphi.append 256 Grid.aux16128.dphi).append 512 (Grid.aux0.dphi.append 256 Grid.aux24320.dphi)).append 1024 Grid.aux32256.dphi)
private theorem q614xRead14Ok : q614xRead14.Valid 1280 Sample.dphi := (((Grid.certified8192.dphi.append Grid.certified16128.dphi).append (Grid.certified0.dphi.append Grid.certified24320.dphi)).append Grid.certified32256.dphi)
private def q614xRead15 : Source := (q614xRead14.block 8 0x4a901aa032a01aa02ac01aa002b002b)
private theorem q614xRead15Ok : q614xRead15.Valid 8 Sample.dphi := (q614xRead14Ok.block (m:=8) (code:=0x4a901aa032a01aa02ac01aa002b002b) (by decide +kernel))
private def q614xRead16 : Source := (q614xRead14.block 8 0x4aa01ab032b01ab02ad01ab002c002c)
private theorem q614xRead16Ok : q614xRead16.Valid 8 Sample.dphi := (q614xRead14Ok.block (m:=8) (code:=0x4aa01ab032b01ab02ad01ab002c002c) (by decide +kernel))
private def q614xRead17 : Source := (((Grid.aux9472.phi.append 256 Grid.aux12288.phi).append 512 (Grid.aux24576.phi.append 256 Grid.aux21248.phi)).append 1024 ((Grid.aux21504.phi.append 256 Grid.aux30720.phi).append 512 (Grid.aux18432.phi.append 256 Grid.aux36864.phi)))
private theorem q614xRead17Ok : q614xRead17.Valid 2048 Sample.phi := (((Grid.certified9472.phi.append Grid.certified12288.phi).append (Grid.certified24576.phi.append Grid.certified21248.phi)).append ((Grid.certified21504.phi.append Grid.certified30720.phi).append (Grid.certified18432.phi.append Grid.certified36864.phi)))
private def q614xRead18 : Source := (q614xRead17.block 8 0x7cc06d105cc04cd035f02cc01e10027)
private theorem q614xRead18Ok : q614xRead18.Valid 8 Sample.phi := (q614xRead17Ok.block (m:=8) (code:=0x7cc06d105cc04cd035f02cc01e10027) (by decide +kernel))
private def q614xRead19 : Source := (((Grid.aux9472.dphi.append 256 Grid.aux12288.dphi).append 512 (Grid.aux24576.dphi.append 256 Grid.aux21248.dphi)).append 1024 ((Grid.aux21504.dphi.append 256 Grid.aux30720.dphi).append 512 (Grid.aux18432.dphi.append 256 Grid.aux36864.dphi)))
private theorem q614xRead19Ok : q614xRead19.Valid 2048 Sample.dphi := (((Grid.certified9472.dphi.append Grid.certified12288.dphi).append (Grid.certified24576.dphi.append Grid.certified21248.dphi)).append ((Grid.certified21504.dphi.append Grid.certified30720.dphi).append (Grid.certified18432.dphi.append Grid.certified36864.dphi)))
private def q614xRead20 : Source := (q614xRead19.block 8 0x7cc06d105cc04cd035f02cc01e10027)
private theorem q614xRead20Ok : q614xRead20.Valid 8 Sample.dphi := (q614xRead19Ok.block (m:=8) (code:=0x7cc06d105cc04cd035f02cc01e10027) (by decide +kernel))
private def q614xRead21 : Source := (q614xRead19.block 8 0x7cd06d205cd04ce036002cd01e20028)
private theorem q614xRead21Ok : q614xRead21.Valid 8 Sample.dphi := (q614xRead19Ok.block (m:=8) (code:=0x7cd06d205cd04ce036002cd01e20028) (by decide +kernel))
private def q614xRead22 : Source := (((Grid.aux8192.sinc.append 256 Grid.aux16128.sinc).append 512 (Grid.aux0.sinc.append 256 Grid.aux24320.sinc)).append 1024 Grid.aux32256.sinc)
private theorem q614xRead22Ok : q614xRead22.Valid 1280 Sample.sinc := (((Grid.certified8192.sinc.append Grid.certified16128.sinc).append (Grid.certified0.sinc.append Grid.certified24320.sinc)).append Grid.certified32256.sinc)
private def q614xRead23 : Source := (q614xRead22.block 8 0x4a901aa032a01aa02ac01aa002b002b)
private theorem q614xRead23Ok : q614xRead23.Valid 8 Sample.sinc := (q614xRead22Ok.block (m:=8) (code:=0x4a901aa032a01aa02ac01aa002b002b) (by decide +kernel))
private def q614xRead24 : Source := (((Grid.aux9472.sinc.append 256 Grid.aux12288.sinc).append 512 (Grid.aux24576.sinc.append 256 Grid.aux21248.sinc)).append 1024 ((Grid.aux21504.sinc.append 256 Grid.aux30720.sinc).append 512 (Grid.aux18432.sinc.append 256 Grid.aux36864.sinc)))
private theorem q614xRead24Ok : q614xRead24.Valid 2048 Sample.sinc := (((Grid.certified9472.sinc.append Grid.certified12288.sinc).append (Grid.certified24576.sinc.append Grid.certified21248.sinc)).append ((Grid.certified21504.sinc.append Grid.certified30720.sinc).append (Grid.certified18432.sinc.append Grid.certified36864.sinc)))
private def q614xRead25 : Source := (q614xRead24.block 8 0x7cd06d205cd04ce036002cd01e20028)
private theorem q614xRead25Ok : q614xRead25.Valid 8 Sample.sinc := (q614xRead24Ok.block (m:=8) (code:=0x7cd06d205cd04ce036002cd01e20028) (by decide +kernel))
private def q614xRead26 : Source := (((Grid.aux8192.th.append 256 Grid.aux16128.th).append 512 (Grid.aux0.th.append 256 Grid.aux24320.th)).append 1024 Grid.aux32256.th)
private theorem q614xRead26Ok : q614xRead26.Valid 1280 Sample.th := (((Grid.certified8192.th.append Grid.certified16128.th).append (Grid.certified0.th.append Grid.certified24320.th)).append Grid.certified32256.th)
private def q614xRead27 : Source := (q614xRead26.block 8 0x4a901aa032a01aa02ac01aa002b002b)
private theorem q614xRead27Ok : q614xRead27.Valid 8 Sample.th := (q614xRead26Ok.block (m:=8) (code:=0x4a901aa032a01aa02ac01aa002b002b) (by decide +kernel))
private def q614xRead28 : Source := (((Grid.aux9472.th.append 256 Grid.aux12288.th).append 512 (Grid.aux24576.th.append 256 Grid.aux21248.th)).append 1024 ((Grid.aux21504.th.append 256 Grid.aux30720.th).append 512 (Grid.aux18432.th.append 256 Grid.aux36864.th)))
private theorem q614xRead28Ok : q614xRead28.Valid 2048 Sample.th := (((Grid.certified9472.th.append Grid.certified12288.th).append (Grid.certified24576.th.append Grid.certified21248.th)).append ((Grid.certified21504.th.append Grid.certified30720.th).append (Grid.certified18432.th.append Grid.certified36864.th)))
private def q614xRead29 : Source := (q614xRead28.block 8 0x7cd06d205cd04ce036002cd01e20028)
private theorem q614xRead29Ok : q614xRead29.Valid 8 Sample.th := (q614xRead28Ok.block (m:=8) (code:=0x7cd06d205cd04ce036002cd01e20028) (by decide +kernel))
def q614xInput : Cubes := ⟨⟨⟨packedWord(8,43,288233674686595072,0xc00000000006000000000240000000003000000000090000000000f0000000000600000000000000000000),true⟩,⟨packedWord(8,43,288234499320315904,0xd800000000090000000002a00000000030000000000a8000000000f0000000000600000000000000000000),true⟩⟩,⟨⟨packedWord(8,0,288230422331200110,0x0),true⟩,⟨packedWord(8,0,288230436624851272,0x0),true⟩⟩,⟨⟨packedWord(8,48,288231475663339520,0xbb7c000000005dbe000000008c9d000000005dbe000000000000000000005dbe000000002edf000000002edf00000000),true⟩,⟨packedWord(8,49,288334546288508928,0x8c9d00000000176f800000000bb7c000000005dbe00000000000000000000176f800000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(8,0,288230376151711744,0x0),true⟩,⟨packedWord(8,40,288230651029618688,0xc000000000c000000000c000000000c00000000000000000004000000000c000000000c000000000),true⟩⟩⟩
def q614xContract : ContractData := ⟨⟨q614xRead2,q614xRead4⟩,⟨⟨packedWord(8,31,288230398163419136,0xa000000140000002800000050000000a000000140000002000000000000000),true⟩,⟨q614xRead5,q614xRead6⟩⟩,⟨⟨packedWord(8,35,288231946230693888,0xb60000001580000002d80000005a0000000b600000016c000000230000000000000000),true⟩,⟨q614xRead7,q614xRead8⟩⟩,⟨packedWord(8,0,288250367272216656,0x0),packedWord(8,0,288256554999992461,0x0)⟩,⟨q614xRead9,q614xRead11⟩,⟨⟨q614xRead13,⟨q614xRead15,q614xRead16⟩⟩,⟨q614xRead18,⟨q614xRead20,q614xRead21⟩⟩⟩,⟨q614xRead23,q614xRead25⟩,⟨q614xRead27,q614xRead29⟩,⟨⟨packedWord(8,36,288231475663339520,0x101e9fe3d0000047240395f7c561c626fdbd825b12083),packedWord(8,39,288231475663339520,0x53cd6c4b0b05504f43374efe18c982a72e322fad8dfd1f7d2)⟩,⟨packedWord(8,42,288239525816073881,0x313cd4bd4f0c4f352f53c313cd4bd4f3d3bcdadb4100000000003d3fd5a0337f3ac73dc457bcfa9e4542),packedWord(8,44,288243570497360276,0xa23517f330a905d7ffec2fabc2b1448e8a680d57603100000000000b201a2105159fc45d1ad2d840a3751256)⟩,⟨packedWord(8,34,288230381254527767,0x12ca8ec460f1b7513cd72f813d60e5033c896d2e5649536b0f03713e4112),packedWord(8,40,288230381985148218,0x15807aad0007314e00d015807aad0fea44cd2c6015807aad003fd4f59d903fd4f59d9)⟩,⟨packedWord(8,40,288230376151711744,0xfbdcfb4c80000000000000000000000000000000),true⟩,⟨packedWord(8,42,288235415140617019,0x287824e407889f01ca6c1399da0c4310f1ba7427e59326887a8d9528029863e2b1e97d6b800000000000),true⟩⟩⟩
theorem q614xContractValid : q614xContract.Valid 8 := ⟨⟨q614xRead2Ok,q614xRead4Ok⟩,⟨q614xRead5Ok,q614xRead6Ok⟩,⟨q614xRead7Ok,q614xRead8Ok⟩,⟨q614xRead9Ok,q614xRead11Ok⟩,⟨⟨q614xRead13Ok,⟨q614xRead15Ok,q614xRead16Ok⟩⟩,⟨q614xRead18Ok,⟨q614xRead20Ok,q614xRead21Ok⟩⟩⟩,⟨q614xRead23Ok,q614xRead25Ok⟩,⟨q614xRead27Ok,q614xRead29Ok⟩⟩
theorem q614xCheck : Quick.ContractData.empty q614xContract 8 .long q614xInput = true := by decide +kernel
theorem q614xDone  : Solved pMidFive .long 1 8 q614xInput := Quick.empty q614xContractValid q614xCheck
end FreeOrder.FullInfo.Packed.GenFiveLong
