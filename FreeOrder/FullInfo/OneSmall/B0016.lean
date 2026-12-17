import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page20
import FreeOrder.FullInfo.PriceGrid.Page21
import FreeOrder.FullInfo.PriceGrid.Page22
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.PriceGrid.Page25
import FreeOrder.FullInfo.PriceGrid.Page26
import FreeOrder.FullInfo.PriceGrid.Page27
import FreeOrder.FullInfo.PriceGrid.Page28
import FreeOrder.FullInfo.PriceGrid.Page32
import FreeOrder.FullInfo.PriceGrid.Page33
import FreeOrder.FullInfo.PriceGrid.Page34
import FreeOrder.FullInfo.PriceGrid.Page35
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.PriceGrid.Page37
import FreeOrder.FullInfo.PriceGrid.Page43
import FreeOrder.FullInfo.PriceGrid.Page44
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOneSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q16xRead1 : Source := (((Grid.page0.discount.append 512 Grid.page43008.discount).append 1024 (Grid.page49152.discount.append 512 Grid.page55296.discount)).append 2048 ((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 Grid.page89088.discount))
private theorem q16xRead1Ok : q16xRead1.Valid 3584 Sample.v := (((Grid.verified0.1.append Grid.verified43008.1).append (Grid.verified49152.1.append Grid.verified55296.1)).append ((Grid.verified67584.1.append Grid.verified73728.1).append Grid.verified89088.1))
private def q16xRead2 : Source := (q16xRead1.block 8 0xc000a00080006000400020000000000)
private theorem q16xRead2Ok : q16xRead2.Valid 8 Sample.v := (q16xRead1Ok.block (m:=8) (code:=0xc000a00080006000400020000000000) (by decide +kernel))
private def q16xRead3 : Source := (((Grid.page0.discount.append 512 Grid.page512.discount).append 1024 (Grid.page46080.discount.append 512 Grid.page52224.discount)).append 2048 ((Grid.page58368.discount.append 512 Grid.page70656.discount).append 1024 (Grid.page76800.discount.append 512 Grid.page92160.discount)))
private theorem q16xRead3Ok : q16xRead3.Valid 4096 Sample.v := (((Grid.verified0.1.append Grid.verified512.1).append (Grid.verified46080.1.append Grid.verified52224.1)).append ((Grid.verified58368.1.append Grid.verified70656.1).append (Grid.verified76800.1.append Grid.verified92160.1)))
private def q16xRead4 : Source := (q16xRead3.block 8 0xe000c000a0008000600040003000180)
private theorem q16xRead4Ok : q16xRead4.Valid 8 Sample.v := (q16xRead3Ok.block (m:=8) (code:=0xe000c000a0008000600040003000180) (by decide +kernel))
private def q16xRead5 : Source := (Grid.page0.discount.pull 8 0x6030180c060300000)
private theorem q16xRead5Ok : q16xRead5.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x6030180c060300000)
private def q16xRead6 : Source := (Grid.page0.discount.pull 8 0x68341a0d068340201)
private theorem q16xRead6Ok : q16xRead6.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x68341a0d068340201)
private def q16xRead7 : Source := ((Grid.page0.discount.pull 2 0x0).append 2 (Grid.page8704.discount.pull 6 0x2c361b0d86c361))
private theorem q16xRead7Ok : q16xRead7.Valid 8 Sample.v :=
  ((Grid.verified0.1.pullFull 2 0x0).append (Grid.verified8704.1.pullFull 6 0x2c361b0d86c361))
private def q16xRead8 : Source := ((Grid.page0.discount.pull 2 0x201).append 2 (Grid.page8704.discount.pull 6 0x2c562b158ac562))
private theorem q16xRead8Ok : q16xRead8.Valid 8 Sample.v :=
  ((Grid.verified0.1.pullFull 2 0x201).append (Grid.verified8704.1.pullFull 6 0x2c562b158ac562))
private def q16xRead9 : Source := (((Grid.page0.discount.append 512 Grid.page42496.discount).append 1024 (Grid.page48640.discount.append 512 Grid.page54784.discount)).append 2048 ((Grid.page67072.discount.append 512 Grid.page73216.discount).append 1024 Grid.page88576.discount))
private theorem q16xRead9Ok : q16xRead9.Valid 3584 Sample.v := (((Grid.verified0.1.append Grid.verified42496.1).append (Grid.verified48640.1.append Grid.verified54784.1)).append ((Grid.verified67072.1.append Grid.verified73216.1).append Grid.verified88576.1))
private def q16xRead10 : Source := (q16xRead9.block 8 0xdf30bf309f307f305f303f300000000)
private theorem q16xRead10Ok : q16xRead10.Valid 8 Sample.v := (q16xRead9Ok.block (m:=8) (code:=0xdf30bf309f307f305f303f300000000) (by decide +kernel))
private def q16xRead11 : Source := (((Grid.page0.discount.append 512 Grid.page512.discount).append 1024 (Grid.page45568.discount.append 512 Grid.page51712.discount)).append 2048 ((Grid.page57856.discount.append 512 Grid.page70144.discount).append 1024 (Grid.page76288.discount.append 512 Grid.page91648.discount)))
private theorem q16xRead11Ok : q16xRead11.Valid 4096 Sample.v := (((Grid.verified0.1.append Grid.verified512.1).append (Grid.verified45568.1.append Grid.verified51712.1)).append ((Grid.verified57856.1.append Grid.verified70144.1).append (Grid.verified76288.1.append Grid.verified91648.1)))
private def q16xRead12 : Source := (q16xRead11.block 8 0xff40df40bf409f407f405f402ea016d)
private theorem q16xRead12Ok : q16xRead12.Valid 8 Sample.v := (q16xRead11Ok.block (m:=8) (code:=0xff40df40bf409f407f405f402ea016d) (by decide +kernel))
private def q16xRead13 : Source := (Grid.aux0.phi.pull 8 0x6030180c060302a12)
private theorem q16xRead13Ok : q16xRead13.Valid 8 Sample.phi :=
  (Grid.certified0.phi.short 8 0x6030180c060302a12 (by decide +kernel))
private def q16xRead14 : Source := (Grid.aux0.dphi.pull 8 0x6030180c060302a12)
private theorem q16xRead14Ok : q16xRead14.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x6030180c060302a12 (by decide +kernel))
private def q16xRead15 : Source := (Grid.aux0.dphi.pull 8 0x68341a0d068342c13)
private theorem q16xRead15Ok : q16xRead15.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x68341a0d068342c13 (by decide +kernel))
private def q16xRead16 : Source := (Grid.aux0.phi.pull 8 0x6030180c06030622b)
private theorem q16xRead16Ok : q16xRead16.Valid 8 Sample.phi :=
  (Grid.certified0.phi.short 8 0x6030180c06030622b (by decide +kernel))
private def q16xRead17 : Source := (Grid.aux0.dphi.pull 8 0x6030180c06030622b)
private theorem q16xRead17Ok : q16xRead17.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x6030180c06030622b (by decide +kernel))
private def q16xRead18 : Source := (Grid.aux0.dphi.pull 8 0x68341a0d06834642c)
private theorem q16xRead18Ok : q16xRead18.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x68341a0d06834642c (by decide +kernel))
private def q16xRead19 : Source := (Grid.aux0.sinc.pull 8 0x6030180c060302a12)
private theorem q16xRead19Ok : q16xRead19.Valid 8 Sample.sinc :=
  (Grid.certified0.sinc.short 8 0x6030180c060302a12 (by decide +kernel))
private def q16xRead20 : Source := (Grid.aux0.sinc.pull 8 0x68341a0d06834642c)
private theorem q16xRead20Ok : q16xRead20.Valid 8 Sample.sinc :=
  (Grid.certified0.sinc.short 8 0x68341a0d06834642c (by decide +kernel))
private def q16xRead21 : Source := (Grid.aux0.th.pull 8 0x6030180c060302a12)
private theorem q16xRead21Ok : q16xRead21.Valid 8 Sample.th :=
  (Grid.certified0.th.short 8 0x6030180c060302a12 (by decide +kernel))
private def q16xRead22 : Source := (Grid.aux0.th.pull 8 0x68341a0d06834642c)
private theorem q16xRead22Ok : q16xRead22.Valid 8 Sample.th :=
  (Grid.certified0.th.short 8 0x68341a0d06834642c (by decide +kernel))
def q16xInput : Cubes := ⟨⟨⟨packedWord(8,45,288230376151711744,0xae00000000048000000000210000000000d8000000000600000000002a00000000000000000000000000000000),true⟩,⟨packedWord(8,45,288230479230926848,0xb34000000004aa00000000225000000000e2800000000654000000002ca0000000000300000000000000000000),true⟩⟩,⟨⟨packedWord(8,0,288230382748781510,0x0),true⟩,⟨packedWord(8,0,288230389345851278,0x0),true⟩⟩,⟨⟨packedWord(8,40,288230376151711744,0xe000000000c000000000),true⟩,⟨packedWord(8,40,288230651029618688,0xc000000000a000000000),true⟩⟩,⟨⟨packedWord(8,40,288230376151711744,0x80000000008000000000800000000080000000008000000000800000000000000000000000000000),true⟩,⟨packedWord(8,40,288230925907525632,0x80000000008000000000800000000080000000008000000000800000000000000000000000000000),true⟩⟩⟩
def q16xContract : ContractData := ⟨⟨q16xRead2,q16xRead4⟩,⟨⟨packedWord(8,32,288230376151711744,0xc0000000c0000000c0000000c0000000c0000000c00000000000000000000000),true⟩,⟨q16xRead5,q16xRead6⟩⟩,⟨⟨packedWord(8,42,288230376151711744,0x8d84000000236100000008d84000000236100000008d8400000023610000000000000000000000000000),true⟩,⟨q16xRead7,q16xRead8⟩⟩,⟨packedWord(8,0,288322002120688299,0x0),packedWord(8,0,288413628089692633,0x0)⟩,⟨q16xRead10,q16xRead12⟩,⟨⟨q16xRead13,⟨q16xRead14,q16xRead15⟩⟩,⟨q16xRead16,⟨q16xRead17,q16xRead18⟩⟩⟩,⟨q16xRead19,q16xRead20⟩,⟨q16xRead21,q16xRead22⟩,⟨⟨packedWord(8,8,288231475663339520,0x9bb0000),packedWord(8,10,288231475663339520,0x802008040af4800000)⟩,⟨packedWord(8,37,288276189136198285,0x8062aaace40312b76520184b3a0f00892e4137fdbd8941bf0336bfd4000000000000000000),packedWord(8,43,288322138776436377,0x8eb3eebe0011d40c0cc002396811b00043ccede20006edd554a00000000003b968e2c6b23978d10b63f)⟩,⟨packedWord(8,42,288231475663339520,0xc00000000030000000000c00000000030000000000c00000000030000000000000000000002492492492),packedWord(8,42,288231632736429203,0xbd004ae630ef4012b98c3bd004ae630ef4012b98c3bd004ae630ef4012b98c30000000000030c30c30c3)⟩,⟨packedWord(8,40,288230376151711744,0xff3b18a090ff3b18a090ff3b18a090ff3b18a091ff3b18a0a4ff3b18a23200000000000000000000),true⟩,⟨packedWord(8,39,288230764887638255,0x2d4137600bced17cea63),true⟩⟩⟩
theorem q16xContractValid : q16xContract.Valid 8 := ⟨⟨q16xRead2Ok,q16xRead4Ok⟩,⟨q16xRead5Ok,q16xRead6Ok⟩,⟨q16xRead7Ok,q16xRead8Ok⟩,⟨q16xRead10Ok,q16xRead12Ok⟩,⟨⟨q16xRead13Ok,⟨q16xRead14Ok,q16xRead15Ok⟩⟩,⟨q16xRead16Ok,⟨q16xRead17Ok,q16xRead18Ok⟩⟩⟩,⟨q16xRead19Ok,q16xRead20Ok⟩,⟨q16xRead21Ok,q16xRead22Ok⟩⟩
theorem q16xCheck : Quick.ContractData.empty q16xContract 8 .small q16xInput = true := by decide +kernel
theorem q16xDone  : Solved pMiddleOne .small 1 8 q16xInput := Quick.empty q16xContractValid q16xCheck
end FreeOrder.FullInfo.Packed.GenOneSmall
