import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page20
import FreeOrder.FullInfo.AuxGrid.Page23
import FreeOrder.FullInfo.AuxGrid.Page26
import FreeOrder.FullInfo.AuxGrid.Page29
import FreeOrder.FullInfo.AuxGrid.Page32
import FreeOrder.FullInfo.AuxGrid.Page35
import FreeOrder.FullInfo.AuxGrid.Page38
import FreeOrder.FullInfo.AuxGrid.Page41
import FreeOrder.FullInfo.AuxGrid.Page44
import FreeOrder.FullInfo.AuxGrid.Page47
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile51712
import FreeOrder.FullInfo.HighGrid.Tile54784
import FreeOrder.FullInfo.HighGrid.Tile57856
import FreeOrder.FullInfo.HighGrid.Tile60928
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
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
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.PriceGrid.Page25
import FreeOrder.FullInfo.PriceGrid.Page26
import FreeOrder.FullInfo.PriceGrid.Page27
import FreeOrder.FullInfo.PriceGrid.Page28
import FreeOrder.FullInfo.PriceGrid.Page29
import FreeOrder.FullInfo.PriceGrid.Page30
import FreeOrder.FullInfo.PriceGrid.Page31
import FreeOrder.FullInfo.MidTenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidTenLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q134xRead1 : Source := ((((Grid.page21504.discount.append 512 Grid.page24576.discount).append 1024 (Grid.page27648.discount.append 512 Grid.page30720.discount)).append 2048 ((Grid.page33792.discount.append 512 Grid.page36864.discount).append 1024 (Grid.page39936.discount.append 512 Grid.page43008.discount))).append 4096 (((Grid.page46080.discount.append 512 Grid.page49152.discount).append 1024 (Grid.page52224.discount.append 512 Grid.page55296.discount)).append 2048 (Grid.page58368.discount.append 512 Grid.page61440.discount)))
private theorem q134xRead1Ok : q134xRead1.Valid 7168 Sample.v := ((((Grid.verified21504.1.append Grid.verified24576.1).append (Grid.verified27648.1.append Grid.verified30720.1)).append ((Grid.verified33792.1.append Grid.verified36864.1).append (Grid.verified39936.1.append Grid.verified43008.1))).append (((Grid.verified46080.1.append Grid.verified49152.1).append (Grid.verified52224.1.append Grid.verified55296.1)).append (Grid.verified58368.1.append Grid.verified61440.1)))
private def q134xRead2 : Source := (q134xRead1.block 14 0x1a00180016001400120010000e000c000a0008000600040002000000)
private theorem q134xRead2Ok : q134xRead2.Valid 14 Sample.v := (q134xRead1Ok.block (m:=14) (code:=0x1a00180016001400120010000e000c000a0008000600040002000000) (by decide +kernel))
private def q134xRead3 : Source := ((((Grid.page24576.discount.append 512 Grid.page27648.discount).append 1024 (Grid.page30720.discount.append 512 Grid.page33792.discount)).append 2048 ((Grid.page36864.discount.append 512 Grid.page39936.discount).append 1024 (Grid.page43008.discount.append 512 Grid.page46080.discount))).append 4096 (((Grid.page49152.discount.append 512 Grid.page52224.discount).append 1024 (Grid.page55296.discount.append 512 Grid.page58368.discount)).append 2048 (Grid.page61440.discount.append 512 Grid.page64512.discount)))
private theorem q134xRead3Ok : q134xRead3.Valid 7168 Sample.v := ((((Grid.verified24576.1.append Grid.verified27648.1).append (Grid.verified30720.1.append Grid.verified33792.1)).append ((Grid.verified36864.1.append Grid.verified39936.1).append (Grid.verified43008.1.append Grid.verified46080.1))).append (((Grid.verified49152.1.append Grid.verified52224.1).append (Grid.verified55296.1.append Grid.verified58368.1)).append (Grid.verified61440.1.append Grid.verified64512.1)))
private def q134xRead4 : Source := (q134xRead3.block 14 0x1a00180016001400120010000e000c000a0008000600040002000000)
private theorem q134xRead4Ok : q134xRead4.Valid 14 Sample.v := (q134xRead3Ok.block (m:=14) (code:=0x1a00180016001400120010000e000c000a0008000600040002000000) (by decide +kernel))
private def q134xRead5 : Source := (Grid.page0.discount.pull 14 0x269349a4d269349a4d269349a4d26934)
private theorem q134xRead5Ok : q134xRead5.Valid 14 Sample.v :=
  (Grid.verified0.1.pullFull 14 0x269349a4d269349a4d269349a4d26934)
private def q134xRead6 : Source := (Grid.page0.discount.pull 14 0x26b359acd66b359acd66b359acd66b35)
private theorem q134xRead6Ok : q134xRead6.Valid 14 Sample.v :=
  (Grid.verified0.1.pullFull 14 0x26b359acd66b359acd66b359acd66b35)
private def q134xRead7 : Source := (Grid.page3072.discount.pull 14 0x1c0e070381c0e070381c0e070381c0df)
private theorem q134xRead7Ok : q134xRead7.Valid 14 Sample.v :=
  (Grid.verified3072.1.pullFull 14 0x1c0e070381c0e070381c0e070381c0df)
private def q134xRead8 : Source := (Grid.page3072.discount.pull 14 0x1c2e170b85c2e170b85c2e170b85c2e0)
private theorem q134xRead8Ok : q134xRead8.Valid 14 Sample.v :=
  (Grid.verified3072.1.pullFull 14 0x1c2e170b85c2e170b85c2e170b85c2e0)
private def q134xRead9 : Source := (Grid.page0.discount.pull 14 0x1c0e070381c0e070381c0e070381c0df)
private theorem q134xRead9Ok : q134xRead9.Valid 14 Sample.v :=
  (Grid.verified0.1.pullFull 14 0x1c0e070381c0e070381c0e070381c0df)
private def q134xRead10 : Source := ((((Grid.page23552.discount.append 512 Grid.page26624.discount).append 1024 (Grid.page29696.discount.append 512 Grid.page32768.discount)).append 2048 ((Grid.page35840.discount.append 512 Grid.page38912.discount).append 1024 (Grid.page41984.discount.append 512 Grid.page45056.discount))).append 4096 (((Grid.page48128.discount.append 512 Grid.page51200.discount).append 1024 (Grid.page54272.discount.append 512 Grid.page57344.discount)).append 2048 (Grid.page60416.discount.append 512 Grid.page63488.discount)))
private theorem q134xRead10Ok : q134xRead10.Valid 7168 Sample.v := ((((Grid.verified23552.1.append Grid.verified26624.1).append (Grid.verified29696.1.append Grid.verified32768.1)).append ((Grid.verified35840.1.append Grid.verified38912.1).append (Grid.verified41984.1.append Grid.verified45056.1))).append (((Grid.verified48128.1.append Grid.verified51200.1).append (Grid.verified54272.1.append Grid.verified57344.1)).append (Grid.verified60416.1.append Grid.verified63488.1)))
private def q134xRead11 : Source := (q134xRead10.block 14 0x1bc219c217c215c213c211c20fc20dc20bc209c207c205c203c201c2)
private theorem q134xRead11Ok : q134xRead11.Valid 14 Sample.v := (q134xRead10Ok.block (m:=14) (code:=0x1bc219c217c215c213c211c20fc20dc20bc209c207c205c203c201c2) (by decide +kernel))
private def q134xRead12 : Source := (Grid.aux512.phi.pull 14 0x7a3d1e8f47a3d1e8f47a3d1e8f47a3d)
private theorem q134xRead12Ok : q134xRead12.Valid 14 Sample.phi :=
  (Grid.certified512.phi.short 14 0x7a3d1e8f47a3d1e8f47a3d1e8f47a3d (by decide +kernel))
private def q134xRead13 : Source := (Grid.aux512.dphi.pull 14 0x7a3d1e8f47a3d1e8f47a3d1e8f47a3d)
private theorem q134xRead13Ok : q134xRead13.Valid 14 Sample.dphi :=
  (Grid.certified512.dphi.short 14 0x7a3d1e8f47a3d1e8f47a3d1e8f47a3d (by decide +kernel))
private def q134xRead14 : Source := (Grid.aux512.dphi.pull 14 0x7c3e1f0f87c3e1f0f87c3e1f0f87c3e)
private theorem q134xRead14Ok : q134xRead14.Valid 14 Sample.dphi :=
  (Grid.certified512.dphi.short 14 0x7c3e1f0f87c3e1f0f87c3e1f0f87c3e (by decide +kernel))
private def q134xRead15 : Source := ((((Grid.aux21248.phi.append 256 Grid.aux24320.phi).append 512 (Grid.aux27392.phi.append 256 Grid.aux30464.phi)).append 1024 ((Grid.aux33536.phi.append 256 Grid.aux36608.phi).append 512 (Grid.aux39680.phi.append 256 Grid.aux42752.phi))).append 2048 (((Grid.aux45824.phi.append 256 Grid.aux48896.phi).append 512 (Grid.aux51968.phi.append 256 Grid.aux55040.phi)).append 1024 (Grid.aux58112.phi.append 256 Grid.aux61184.phi)))
private theorem q134xRead15Ok : q134xRead15.Valid 3584 Sample.phi := ((((Grid.certified21248.phi.append Grid.certified24320.phi).append (Grid.certified27392.phi.append Grid.certified30464.phi)).append ((Grid.certified33536.phi.append Grid.certified36608.phi).append (Grid.certified39680.phi.append Grid.certified42752.phi))).append (((Grid.certified45824.phi.append Grid.certified48896.phi).append (Grid.certified51968.phi.append Grid.certified55040.phi)).append (Grid.certified58112.phi.append Grid.certified61184.phi)))
private def q134xRead16 : Source := (q134xRead15.block 14 0xd200c200b200a200920082007200620052004200320022001200021)
private theorem q134xRead16Ok : q134xRead16.Valid 14 Sample.phi := (q134xRead15Ok.block (m:=14) (code:=0xd200c200b200a200920082007200620052004200320022001200021) (by decide +kernel))
private def q134xRead17 : Source := ((((Grid.aux21248.dphi.append 256 Grid.aux24320.dphi).append 512 (Grid.aux27392.dphi.append 256 Grid.aux30464.dphi)).append 1024 ((Grid.aux33536.dphi.append 256 Grid.aux36608.dphi).append 512 (Grid.aux39680.dphi.append 256 Grid.aux42752.dphi))).append 2048 (((Grid.aux45824.dphi.append 256 Grid.aux48896.dphi).append 512 (Grid.aux51968.dphi.append 256 Grid.aux55040.dphi)).append 1024 (Grid.aux58112.dphi.append 256 Grid.aux61184.dphi)))
private theorem q134xRead17Ok : q134xRead17.Valid 3584 Sample.dphi := ((((Grid.certified21248.dphi.append Grid.certified24320.dphi).append (Grid.certified27392.dphi.append Grid.certified30464.dphi)).append ((Grid.certified33536.dphi.append Grid.certified36608.dphi).append (Grid.certified39680.dphi.append Grid.certified42752.dphi))).append (((Grid.certified45824.dphi.append Grid.certified48896.dphi).append (Grid.certified51968.dphi.append Grid.certified55040.dphi)).append (Grid.certified58112.dphi.append Grid.certified61184.dphi)))
private def q134xRead18 : Source := (q134xRead17.block 14 0xd200c200b200a200920082007200620052004200320022001200021)
private theorem q134xRead18Ok : q134xRead18.Valid 14 Sample.dphi := (q134xRead17Ok.block (m:=14) (code:=0xd200c200b200a200920082007200620052004200320022001200021) (by decide +kernel))
private def q134xRead19 : Source := (q134xRead17.block 14 0xd210c210b210a210921082107210621052104210321022101210022)
private theorem q134xRead19Ok : q134xRead19.Valid 14 Sample.dphi := (q134xRead17Ok.block (m:=14) (code:=0xd210c210b210a210921082107210621052104210321022101210022) (by decide +kernel))
private def q134xRead20 : Source := (Grid.aux512.sinc.pull 14 0x7a3d1e8f47a3d1e8f47a3d1e8f47a3d)
private theorem q134xRead20Ok : q134xRead20.Valid 14 Sample.sinc :=
  (Grid.certified512.sinc.short 14 0x7a3d1e8f47a3d1e8f47a3d1e8f47a3d (by decide +kernel))
private def q134xRead21 : Source := ((((Grid.aux21248.sinc.append 256 Grid.aux24320.sinc).append 512 (Grid.aux27392.sinc.append 256 Grid.aux30464.sinc)).append 1024 ((Grid.aux33536.sinc.append 256 Grid.aux36608.sinc).append 512 (Grid.aux39680.sinc.append 256 Grid.aux42752.sinc))).append 2048 (((Grid.aux45824.sinc.append 256 Grid.aux48896.sinc).append 512 (Grid.aux51968.sinc.append 256 Grid.aux55040.sinc)).append 1024 (Grid.aux58112.sinc.append 256 Grid.aux61184.sinc)))
private theorem q134xRead21Ok : q134xRead21.Valid 3584 Sample.sinc := ((((Grid.certified21248.sinc.append Grid.certified24320.sinc).append (Grid.certified27392.sinc.append Grid.certified30464.sinc)).append ((Grid.certified33536.sinc.append Grid.certified36608.sinc).append (Grid.certified39680.sinc.append Grid.certified42752.sinc))).append (((Grid.certified45824.sinc.append Grid.certified48896.sinc).append (Grid.certified51968.sinc.append Grid.certified55040.sinc)).append (Grid.certified58112.sinc.append Grid.certified61184.sinc)))
private def q134xRead22 : Source := (q134xRead21.block 14 0xd210c210b210a210921082107210621052104210321022101210022)
private theorem q134xRead22Ok : q134xRead22.Valid 14 Sample.sinc := (q134xRead21Ok.block (m:=14) (code:=0xd210c210b210a210921082107210621052104210321022101210022) (by decide +kernel))
private def q134xRead23 : Source := (Grid.aux512.th.pull 14 0x7a3d1e8f47a3d1e8f47a3d1e8f47a3d)
private theorem q134xRead23Ok : q134xRead23.Valid 14 Sample.th :=
  (Grid.certified512.th.short 14 0x7a3d1e8f47a3d1e8f47a3d1e8f47a3d (by decide +kernel))
private def q134xRead24 : Source := ((((Grid.aux21248.th.append 256 Grid.aux24320.th).append 512 (Grid.aux27392.th.append 256 Grid.aux30464.th)).append 1024 ((Grid.aux33536.th.append 256 Grid.aux36608.th).append 512 (Grid.aux39680.th.append 256 Grid.aux42752.th))).append 2048 (((Grid.aux45824.th.append 256 Grid.aux48896.th).append 512 (Grid.aux51968.th.append 256 Grid.aux55040.th)).append 1024 (Grid.aux58112.th.append 256 Grid.aux61184.th)))
private theorem q134xRead24Ok : q134xRead24.Valid 3584 Sample.th := ((((Grid.certified21248.th.append Grid.certified24320.th).append (Grid.certified27392.th.append Grid.certified30464.th)).append ((Grid.certified33536.th.append Grid.certified36608.th).append (Grid.certified39680.th.append Grid.certified42752.th))).append (((Grid.certified45824.th.append Grid.certified48896.th).append (Grid.certified51968.th.append Grid.certified55040.th)).append (Grid.certified58112.th.append Grid.certified61184.th)))
private def q134xRead25 : Source := (q134xRead24.block 14 0xd210c210b210a210921082107210621052104210321022101210022)
private theorem q134xRead25Ok : q134xRead25.Valid 14 Sample.th := (q134xRead24Ok.block (m:=14) (code:=0xd210c210b210a210921082107210621052104210321022101210022) (by decide +kernel))
def q134xInput : Cubes := ⟨⟨⟨packedWord(14,44,288236148587757568,0x9c0000000009000000000084000000000780000000006c0000000006000000000054000000000480000000003c0000000003000000000024000000000180000000000c00000000000000000000),true⟩,⟨packedWord(14,44,288236973221478400,0x9c0000000009000000000084000000000780000000006c0000000006000000000054000000000480000000003c0000000003000000000024000000000180000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(14,0,288230530083339632,0x0),true⟩,⟨packedWord(14,0,288230596054037300,0x0),true⟩⟩,⟨⟨packedWord(14,0,288231475663339520,0x0),true⟩,⟨packedWord(14,47,288271182175816143,0x257f8db6dc19c0484000012680908000024cd64592492869ac8b249250d2ada8924930d55b51249261a808eb6db7005011d6db6e00956cd24924f42ad9a49249e82ad7db6db7a055afb6db6f4000000000000),true⟩⟩,⟨⟨packedWord(14,28,288230376151717251,0x4ae70004ae70019a970019a970077b0a0077b0a021d182021d182097db28097db282a8dd452a8dd45bebb700),true⟩,⟨packedWord(14,0,288231475663339520,0x0),true⟩⟩⟩
def q134xContract : ContractData := ⟨⟨q134xRead2,q134xRead4⟩,⟨⟨packedWord(14,0,288230458829832192,0x0),true⟩,⟨q134xRead5,q134xRead6⟩⟩,⟨⟨packedWord(14,29,288231260646539264,0x200000010000000800000040000002000000100000008000000400000020000001000000080000004000000200000000000000),true⟩,⟨q134xRead7,q134xRead8⟩⟩,⟨packedWord(14,0,288235873709850604,0x0),packedWord(14,0,288238229806195891,0x0)⟩,⟨q134xRead9,q134xRead11⟩,⟨⟨q134xRead12,⟨q134xRead13,q134xRead14⟩⟩,⟨q134xRead16,⟨q134xRead18,q134xRead19⟩⟩⟩,⟨q134xRead20,q134xRead22⟩,⟨q134xRead23,q134xRead25⟩,⟨⟨packedWord(14,24,288231475663339520,0x200000c0000360000f600044f00134f00568c0183e206ca611e6ee588649a),packedWord(14,36,288240988605012343,0xa7c44db6d)⟩,⟨packedWord(14,29,288233199738686243,0x27f861ad3fc30d69fe186b4ff0c35a7f861ad3fc30d69fe186b4ff0c35a7f861ad3fc30d69fe186b4ff0c35a7f861ac0000000),packedWord(14,35,288238207477179570,0x2996aea7ad32bf9535a6520f6ef4c8b314b698acd707d2f9acdbea57d18e5d490585cf289c34fd1cf078a92194c8e6de102527cbd55ea5163f800000000)⟩,⟨packedWord(14,35,288230386451371111,0x206f7671088fa91de1b33695a04d16fab18cda2adb0210f622d0531b883a8cde30b899f9a3c7984d4d56a62bd1d73511d0aa77ba480083f1d),packedWord(14,0,288231475663339520,0x0)⟩,⟨packedWord(14,0,288230376151711744,0x0),true⟩,⟨packedWord(14,42,288235108570045340,0xbfbbd15ae8ecf70c5758aa7ab26cb0e66c871d50718e381ee35420393d0a33c731d7adcce19353b1672155fbfb5fc291a0046447c364a3a89ed094f635a7161334c1ffd480000000000),true⟩⟩⟩
theorem q134xContractValid : q134xContract.Valid 14 := ⟨⟨q134xRead2Ok,q134xRead4Ok⟩,⟨q134xRead5Ok,q134xRead6Ok⟩,⟨q134xRead7Ok,q134xRead8Ok⟩,⟨q134xRead9Ok,q134xRead11Ok⟩,⟨⟨q134xRead12Ok,⟨q134xRead13Ok,q134xRead14Ok⟩⟩,⟨q134xRead16Ok,⟨q134xRead18Ok,q134xRead19Ok⟩⟩⟩,⟨q134xRead20Ok,q134xRead22Ok⟩,⟨q134xRead23Ok,q134xRead25Ok⟩⟩
def q134xLeft : Cubes := ⟨⟨⟨packedWord(14,44,288236148587757568,0x9c0000000009000000000084000000000780000000006c0000000006000000000054000000000480000000003c0000000003000000000024000000000180000000000c00000000000000000000),true⟩,⟨packedWord(14,44,288236973221478400,0x9c0000000009000000000084000000000780000000006c0000000006000000000054000000000480000000003c0000000003000000000024000000000180000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(14,0,288230530083339632,0x0),true⟩,⟨packedWord(14,0,288230596054037300,0x0),true⟩⟩,⟨⟨packedWord(14,0,288231475663339520,0x0),true⟩,⟨packedWord(14,47,288271180258420029,0x22d21000009fc048b24925b875da89249464d6475b6dbab181b349249932adafb6db79f4aff1b6db83280908000024cd6459249286956d449249862023adb6dc002ad9a49249e82ad7db6db7a000000000000),true⟩⟩,⟨⟨packedWord(14,28,288230376151723403,0x32df0009e91001828f0036538007630200fd622021b97a04797f1097c3201417ab52a8c53d5a163cabeb9ef8),true⟩,⟨packedWord(14,27,288230925907531461,0x19700009e92003052000d94e003b18100fd62204372f411e5fc84be1901417ab65518a7d6858f2df5cf7c),true⟩⟩⟩
def q134xRight : Cubes := ⟨⟨⟨packedWord(14,44,288236148587757568,0x9c0000000009000000000084000000000780000000006c0000000006000000000054000000000480000000003c0000000003000000000024000000000180000000000c00000000000000000000),true⟩,⟨packedWord(14,44,288236973221478400,0x9c0000000009000000000084000000000780000000006c0000000006000000000054000000000480000000003c0000000003000000000024000000000180000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(14,0,288230530083339632,0x0),true⟩,⟨packedWord(14,0,288230596054037300,0x0),true⟩⟩,⟨⟨packedWord(14,0,288231475663339520,0x0),true⟩,⟨packedWord(14,47,288271180258420029,0x22d21000009fc048b24925b875da89249464d6475b6dbab181b349249932adafb6db79f4aff1b6db83280908000024cd6459249286956d449249862023adb6dc002ad9a49249e82ad7db6db7a000000000000),true⟩⟩,⟨⟨packedWord(14,27,288230925907531461,0x19700009e92003052000d94e003b18100fd62204372f411e5fc84be1901417ab65518a7d6858f2df5cf7c),true⟩,⟨packedWord(14,0,288231475663339520,0x0),true⟩⟩⟩
theorem q134xCheck : Quick.ContractData.branchTo q134xContract 14 .long q134xInput .b ⟨packedWord(14,35,288231446035786875,0x240041f8ec5f98c8ac87715ec5d04cea66d5f2ed24dd3b265916d6ef1a5b6acce6878cd7221140528664778542b3b13d862e49c7646f59a7d4800000000),true⟩ ⟨packedWord(14,0,288230847370980803,0x0),true⟩ q134xLeft q134xRight = true := by decide +kernel
theorem q134xDone : Links .long 14 q134xInput q134xLeft q134xRight := Links.quick q134xContractValid q134xCheck
end FreeOrder.FullInfo.Packed.GenMidTenLong
