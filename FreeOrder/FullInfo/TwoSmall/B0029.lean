import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.MiddleTwo
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenTwoSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q29xRead1 : Source := (((Grid.page0.discount.slice 0 1).append 1 (Grid.page8704.discount.slice 416 1)).append 2 (Grid.page0.discount.pull 7 0x180006000000))
private theorem q29xRead1Ok : q29xRead1.Valid 9 Sample.v :=
  (((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified8704.1.slice (i:=416) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 7 0x180006000000))
private def q29xRead2 : Source := ((Grid.page0.discount.append 512 Grid.page9216.discount).append 1024 Grid.page512.discount)
private theorem q29xRead2Ok : q29xRead2.Valid 1536 Sample.v := ((Grid.verified0.1.append Grid.verified9216.1).append Grid.verified512.1)
private def q29xRead3 : Source := (q29xRead2.block 9 0x500018005000180044000c000c002000060)
private theorem q29xRead3Ok : q29xRead3.Valid 9 Sample.v := (q29xRead2Ok.block (m:=9) (code:=0x500018005000180044000c000c002000060) (by decide +kernel))
private def q29xRead4 : Source := (Grid.page0.discount.pull 9 0x0)
private theorem q29xRead4Ok : q29xRead4.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x0)
private def q29xRead5 : Source := (Grid.page0.discount.pull 9 0x1008040201008040201)
private theorem q29xRead5Ok : q29xRead5.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x1008040201008040201)
private def q29xRead6 : Source := (((Grid.page0.discount.slice 0 1).append 1 (Grid.page6656.discount.slice 416 1)).append 2 (Grid.page0.discount.pull 7 0x14f0053c0000))
private theorem q29xRead6Ok : q29xRead6.Valid 9 Sample.v :=
  (((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified6656.1.slice (i:=416) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 7 0x14f0053c0000))
private def q29xRead7 : Source := (((Grid.page0.discount.slice 1 1).append 1 (Grid.page6656.discount.slice 417 1)).append 2 (Grid.page0.discount.pull 7 0x4035000d400201))
private theorem q29xRead7Ok : q29xRead7.Valid 9 Sample.v :=
  (((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified6656.1.slice (i:=417) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 7 0x4035000d400201))
private def q29xRead8 : Source := (((Grid.page0.discount.slice 0 1).append 1 (Grid.page8704.discount.slice 414 1)).append 2 (Grid.page0.discount.pull 7 0x138004f40000))
private theorem q29xRead8Ok : q29xRead8.Valid 9 Sample.v :=
  (((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified8704.1.slice (i:=414) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 7 0x138004f40000))
private def q29xRead9 : Source := (q29xRead2.block 9 0x4d4015b04d8015e041b00a100a202000044)
private theorem q29xRead9Ok : q29xRead9.Valid 9 Sample.v := (q29xRead2Ok.block (m:=9) (code:=0x4d4015b04d8015e041b00a100a202000044) (by decide +kernel))
private def q29xRead10 : Source := (Grid.aux0.phi.pull 9 0x2b1209c42240f074001b)
private theorem q29xRead10Ok : q29xRead10.Valid 9 Sample.phi :=
  (Grid.certified0.phi.short 9 0x2b1209c42240f074001b (by decide +kernel))
private def q29xRead11 : Source := (Grid.aux0.dphi.pull 9 0x2b1209c42240f074001b)
private theorem q29xRead11Ok : q29xRead11.Valid 9 Sample.dphi :=
  (Grid.certified0.dphi.short 9 0x2b1209c42240f074001b (by decide +kernel))
private def q29xRead12 : Source := (Grid.aux0.dphi.pull 9 0x2c128a044250f878021c)
private theorem q29xRead12Ok : q29xRead12.Valid 9 Sample.dphi :=
  (Grid.certified0.dphi.short 9 0x2c128a044250f878021c (by decide +kernel))
private def q29xRead13 : Source := (Grid.aux0.phi.pull 9 0x512391c7a421c0cc0230)
private theorem q29xRead13Ok : q29xRead13.Valid 9 Sample.phi :=
  (Grid.certified0.phi.short 9 0x512391c7a421c0cc0230 (by decide +kernel))
private def q29xRead14 : Source := (Grid.aux0.dphi.pull 9 0x512391c7a421c0cc0230)
private theorem q29xRead14Ok : q29xRead14.Valid 9 Sample.dphi :=
  (Grid.certified0.dphi.short 9 0x512391c7a421c0cc0230 (by decide +kernel))
private def q29xRead15 : Source := (Grid.aux0.dphi.pull 9 0x52241207c431c8d00431)
private theorem q29xRead15Ok : q29xRead15.Valid 9 Sample.dphi :=
  (Grid.certified0.dphi.short 9 0x52241207c431c8d00431 (by decide +kernel))
private def q29xRead16 : Source := (Grid.aux0.sinc.pull 9 0x2b1209c42240f074001b)
private theorem q29xRead16Ok : q29xRead16.Valid 9 Sample.sinc :=
  (Grid.certified0.sinc.short 9 0x2b1209c42240f074001b (by decide +kernel))
private def q29xRead17 : Source := (Grid.aux0.sinc.pull 9 0x52241207c431c8d00431)
private theorem q29xRead17Ok : q29xRead17.Valid 9 Sample.sinc :=
  (Grid.certified0.sinc.short 9 0x52241207c431c8d00431 (by decide +kernel))
private def q29xRead18 : Source := (Grid.aux0.th.pull 9 0x2b1209c42240f074001b)
private theorem q29xRead18Ok : q29xRead18.Valid 9 Sample.th :=
  (Grid.certified0.th.short 9 0x2b1209c42240f074001b (by decide +kernel))
private def q29xRead19 : Source := (Grid.aux0.th.pull 9 0x52241207c431c8d00431)
private theorem q29xRead19Ok : q29xRead19.Valid 9 Sample.th :=
  (Grid.certified0.th.short 9 0x52241207c431c8d00431 (by decide +kernel))
def q29xInput : Cubes := ⟨⟨⟨packedWord(9,42,288230376151711744,0x18000000000000000000018000000000000000000000000000008e8000000000000000000),true⟩,⟨packedWord(9,42,288230401921515520,0x2a00000000048000000002a00000000048000000001e000000000180000000006000000008e8000000000000000000),true⟩⟩,⟨⟨packedWord(9,0,288230389345851277,0x0),true⟩,⟨packedWord(9,0,288230398141944300,0x0),true⟩⟩,⟨⟨packedWord(9,40,288230376151711744,0xe000000000c000000000d000000000b000000000c000000000a000000000980000000000000000009000000000),true⟩,⟨packedWord(9,40,288230393331580928,0xfc00000000dc00000000dc00000000bc00000000cc00000000ac000000009c0000000000000000009400000000),true⟩⟩,⟨⟨packedWord(9,39,288230376151711744,0x20000000000000000000),true⟩,⟨packedWord(9,39,288230513590665216,0x2000000000400000000080000000010000000002000000000400000000000000000030000000000000000000),true⟩⟩⟩
def q29xContract : ContractData := ⟨⟨q29xRead1,q29xRead3⟩,⟨⟨packedWord(9,0,288230376151711744,0x0),true⟩,⟨q29xRead4,q29xRead5⟩⟩,⟨⟨packedWord(9,41,288230376151711744,0x53c0000000000000000014f000000000000000000000000000374000000000000000000),true⟩,⟨q29xRead6,q29xRead7⟩⟩,⟨packedWord(9,0,288285351733099344,0x0),packedWord(9,0,288322002120695245,0x0)⟩,⟨q29xRead8,q29xRead9⟩,⟨⟨q29xRead10,⟨q29xRead11,q29xRead12⟩⟩,⟨q29xRead13,⟨q29xRead14,q29xRead15⟩⟩⟩,⟨q29xRead16,q29xRead17⟩,⟨q29xRead18,q29xRead19⟩,⟨⟨packedWord(9,42,288231475663339520,0x257ae3adeed000000000035211b3fec800000000000000000000000b80df0c080000000000),packedWord(9,43,288231475663339520,0x1847c332c25800000000005f6eb13dd47000000000000000000000001823a23ee80000000000)⟩,⟨packedWord(9,42,288255188340815860,0x26ef64843439bbd9210d0f62d808e57f9bbd9210d0f66d685f5959bbd9210d0e6ef6484343000000000026ef6484343),packedWord(9,43,288271824568719303,0x7a5bf94fe0db77de92c975ea6de1ee0fedff6b7ac0feb5317bdfe19945b1b55db330b5821884000000000045133f89417)⟩,⟨packedWord(9,40,288231475663339520,0x2492492492249249249255555555553b13b13b13745d1745d199999999990000000000af286bca1a),packedWord(9,40,288231475663339520,0x249249249355555555563b13b13b14745d1745d25555555556999999999aaf286bca1b0000000000c71c71c71d)⟩,⟨packedWord(9,40,288230376151711744,0xfff460173b0000000000),true⟩,⟨packedWord(9,40,288230473335727743,0x9e641e5e6c92b33b3aa892b335071e8623b679e58c8a6a30df7f772e70be787b0ae828000000000074db6ab851),true⟩⟩⟩
theorem q29xContractValid : q29xContract.Valid 9 := ⟨⟨q29xRead1Ok,q29xRead3Ok⟩,⟨q29xRead4Ok,q29xRead5Ok⟩,⟨q29xRead6Ok,q29xRead7Ok⟩,⟨q29xRead8Ok,q29xRead9Ok⟩,⟨⟨q29xRead10Ok,⟨q29xRead11Ok,q29xRead12Ok⟩⟩,⟨q29xRead13Ok,⟨q29xRead14Ok,q29xRead15Ok⟩⟩⟩,⟨q29xRead16Ok,q29xRead17Ok⟩,⟨q29xRead18Ok,q29xRead19Ok⟩⟩
theorem q29xCheck : Quick.ContractData.empty q29xContract 9 .small q29xInput = true := by decide +kernel
theorem q29xDone  : Solved pMiddleTwo .small 1 9 q29xInput := Quick.empty q29xContractValid q29xCheck
end FreeOrder.FullInfo.Packed.GenTwoSmall
