import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.MiddleFour
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFourSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q75xRead1 : Source := (((Grid.page0.discount.pull 2 0x6030).append 2 (Grid.page7168.discount.slice 32 1)).append 3 (Grid.page0.discount.pull 7 0x180000000000))
private theorem q75xRead1Ok : q75xRead1.Valid 10 Sample.v :=
  (((Grid.verified0.1.pullFull 2 0x6030).append (Grid.verified7168.1.slice (i:=32) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 7 0x180000000000))
private def q75xRead2 : Source := ((Grid.page0.discount.append 512 Grid.page7168.discount).append 1024 Grid.page512.discount)
private theorem q75xRead2Ok : q75xRead2.Valid 1536 Sample.v := ((Grid.verified0.1.append Grid.verified7168.1).append Grid.verified512.1)
private def q75xRead3 : Source := (q75xRead2.block 10 0x5000180050001800180018000c0028000600060)
private theorem q75xRead3Ok : q75xRead3.Valid 10 Sample.v := (q75xRead2Ok.block (m:=10) (code:=0x5000180050001800180018000c0028000600060) (by decide +kernel))
private def q75xRead4 : Source := (Grid.page0.discount.pull 10 0x0)
private theorem q75xRead4Ok : q75xRead4.Valid 10 Sample.v :=
  (Grid.verified0.1.pullFull 10 0x0)
private def q75xRead5 : Source := (Grid.page0.discount.pull 10 0x201008040201008040201)
private theorem q75xRead5Ok : q75xRead5.Valid 10 Sample.v :=
  (Grid.verified0.1.pullFull 10 0x201008040201008040201)
private def q75xRead6 : Source := (((Grid.page0.discount.pull 2 0x0).append 2 (Grid.page5120.discount.slice 276 1)).append 3 (Grid.page0.discount.pull 7 0x11a000000000))
private theorem q75xRead6Ok : q75xRead6.Valid 10 Sample.v :=
  (((Grid.verified0.1.pullFull 2 0x0).append (Grid.verified5120.1.slice (i:=276) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 7 0x11a000000000))
private def q75xRead7 : Source := (((Grid.page0.discount.pull 2 0x201).append 2 (Grid.page5120.discount.slice 277 1)).append 3 (Grid.page0.discount.pull 7 0x4031b008040201))
private theorem q75xRead7Ok : q75xRead7.Valid 10 Sample.v :=
  (((Grid.verified0.1.pullFull 2 0x201).append (Grid.verified5120.1.slice (i:=277) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 7 0x4031b008040201))
private def q75xRead8 : Source := (((Grid.page0.discount.pull 2 0x0).append 2 (Grid.page7168.discount.slice 26 1)).append 3 (Grid.page0.discount.pull 7 0xe9000000000))
private theorem q75xRead8Ok : q75xRead8.Valid 10 Sample.v :=
  (((Grid.verified0.1.pullFull 2 0x0).append (Grid.verified7168.1.slice (i:=26) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 7 0xe9000000000))
private def q75xRead9 : Source := (q75xRead2.block 10 0x4940123049c012b012f013300770280001c001e)
private theorem q75xRead9Ok : q75xRead9.Valid 10 Sample.v := (q75xRead2Ok.block (m:=10) (code:=0x4940123049c012b012f013300770280001c001e) (by decide +kernel))
private def q75xRead10 : Source := (Grid.aux0.phi.pull 10 0xd65c31950a04c240008641)
private theorem q75xRead10Ok : q75xRead10.Valid 10 Sample.phi :=
  (Grid.certified0.phi.short 10 0xd65c31950a04c240008641 (by decide +kernel))
private def q75xRead11 : Source := (Grid.aux0.dphi.pull 10 0xd65c31950a04c240008641)
private theorem q75xRead11Ok : q75xRead11.Valid 10 Sample.dphi :=
  (Grid.certified0.dphi.short 10 0xd65c31950a04c240008641 (by decide +kernel))
private def q75xRead12 : Source := (Grid.aux0.dphi.pull 10 0xd85d32154a24d248048842)
private theorem q75xRead12Ok : q75xRead12.Valid 10 Sample.dphi :=
  (Grid.certified0.dphi.short 10 0xd85d32154a24d248048842 (by decide +kernel))
private def q75xRead13 : Source := (Grid.aux0.phi.pull 10 0x158964b204ec7035814a450)
private theorem q75xRead13Ok : q75xRead13.Valid 10 Sample.phi :=
  (Grid.certified0.phi.short 10 0x158964b204ec7035814a450 (by decide +kernel))
private def q75xRead14 : Source := (Grid.aux0.dphi.pull 10 0x158964b204ec7035814a450)
private theorem q75xRead14Ok : q75xRead14.Valid 10 Sample.dphi :=
  (Grid.certified0.dphi.short 10 0x158964b204ec7035814a450 (by decide +kernel))
private def q75xRead15 : Source := (Grid.aux0.dphi.pull 10 0x15a974ba08ee7136018a651)
private theorem q75xRead15Ok : q75xRead15.Valid 10 Sample.dphi :=
  (Grid.certified0.dphi.short 10 0x15a974ba08ee7136018a651 (by decide +kernel))
private def q75xRead16 : Source := (Grid.aux0.sinc.pull 10 0xd65c31950a04c240008641)
private theorem q75xRead16Ok : q75xRead16.Valid 10 Sample.sinc :=
  (Grid.certified0.sinc.short 10 0xd65c31950a04c240008641 (by decide +kernel))
private def q75xRead17 : Source := (Grid.aux0.sinc.pull 10 0x15a974ba08ee7136018a651)
private theorem q75xRead17Ok : q75xRead17.Valid 10 Sample.sinc :=
  (Grid.certified0.sinc.short 10 0x15a974ba08ee7136018a651 (by decide +kernel))
private def q75xRead18 : Source := (Grid.aux0.th.pull 10 0xd65c31950a04c240008641)
private theorem q75xRead18Ok : q75xRead18.Valid 10 Sample.th :=
  (Grid.certified0.th.short 10 0xd65c31950a04c240008641 (by decide +kernel))
private def q75xRead19 : Source := (Grid.aux0.th.pull 10 0x15a974ba08ee7136018a651)
private theorem q75xRead19Ok : q75xRead19.Valid 10 Sample.th :=
  (Grid.certified0.th.short 10 0x15a974ba08ee7136018a651 (by decide +kernel))
def q75xInput : Cubes := ⟨⟨⟨packedWord(10,41,288230376151711744,0xc00000000000000000000000000000000000000000000000007080000000006000000000300000000),true⟩,⟨packedWord(10,41,288230401921515520,0x540000000012000000001500000000048000000002400000000120000000003000000007080000000000000000000000000000),true⟩⟩,⟨⟨packedWord(10,0,288230409137060577,0x0),true⟩,⟨packedWord(10,33,288230415734130344,0x3126e978f89374bc7c49ba5e3e24dd2f1f126e978f89374bc7c49ba5e3e24dd2f1c0000000000000000),true⟩⟩,⟨⟨packedWord(10,40,288230376151711744,0xe000000000c000000000d000000000b000000000a800000000a000000000980000000000000000008c000000008800000000),true⟩,⟨packedWord(10,40,288230410511450112,0xf800000000d800000000d800000000b800000000a800000000a0000000009800000000000000000088000000008400000000),true⟩⟩,⟨⟨packedWord(10,36,288230376151711744,0x800000000000000000000000000),true⟩,⟨packedWord(10,39,288230410511450112,0x3c000000007800000000f000000000e000000001c000000003800000000300000000020000000000000000000000000000),true⟩⟩⟩
def q75xContract : ContractData := ⟨⟨q75xRead1,q75xRead3⟩,⟨⟨packedWord(10,0,288230376151711744,0x0),true⟩,⟨q75xRead4,q75xRead5⟩⟩,⟨⟨packedWord(10,41,288230376151711744,0x8d0000000000000000000000000000000000000000000000005450000000000000000000000000000),true⟩,⟨q75xRead6,q75xRead7⟩⟩,⟨packedWord(10,42,288256554999991893,0xfdf7df7e25bf7df7df896),packedWord(10,0,288267026539304589,0x0)⟩,⟨q75xRead8,q75xRead9⟩,⟨⟨q75xRead10,⟨q75xRead11,q75xRead12⟩⟩,⟨q75xRead13,⟨q75xRead14,q75xRead15⟩⟩⟩,⟨q75xRead16,q75xRead17⟩,⟨q75xRead18,q75xRead19⟩,⟨⟨packedWord(10,42,288231475663339520,0xa5e7ceedd6c0000000000000000000000000000000000000000000779645587000000000000000000000),packedWord(10,44,288231475663339520,0x8480ba8b3ec00000000000000000000000000000000000000000000007dd78acb90000000000000000000000)⟩,⟨packedWord(10,42,288241538984091134,0x7024745227dc091d1489f85d9ce8e835c091d1489f7024745227dc091d1489f7024745227c0000000000ef2064112dbbc819044b6),packedWord(10,42,288246060568473402,0xef87109ae5efeca22b60ff085634b52b02c8cbaa53c13206712bf06c7638919a9365d7342400000000009d76a4971ba76da90fcda)⟩,⟨packedWord(10,40,288231475663339520,0x249249249224924924925555555555745d1745d1861861861899999999990000000000c71c71c71cd41d41d41d),packedWord(10,40,288231475663339520,0x249249249355555555563b13b13b14745d1745d28618618619999999999aaf286bca1b0000000000d41d41d41ee1e1e1e1e2)⟩,⟨packedWord(10,40,288230376151711744,0xfff97e48d700000000000000000000),true⟩,⟨packedWord(10,40,288230513590665216,0x9503a1f18689531416858952ef3e6d7cc3bca1767617467bc772a3ebf65c6f1b44269e000000000067c3533de965dd3c37d8),true⟩⟩⟩
theorem q75xContractValid : q75xContract.Valid 10 := ⟨⟨q75xRead1Ok,q75xRead3Ok⟩,⟨q75xRead4Ok,q75xRead5Ok⟩,⟨q75xRead6Ok,q75xRead7Ok⟩,⟨q75xRead8Ok,q75xRead9Ok⟩,⟨⟨q75xRead10Ok,⟨q75xRead11Ok,q75xRead12Ok⟩⟩,⟨q75xRead13Ok,⟨q75xRead14Ok,q75xRead15Ok⟩⟩⟩,⟨q75xRead16Ok,q75xRead17Ok⟩,⟨q75xRead18Ok,q75xRead19Ok⟩⟩
theorem q75xCheck : Quick.ContractData.empty q75xContract 10 .small q75xInput = true := by decide +kernel
theorem q75xDone  : Solved pMiddleFour .small 1 10 q75xInput := Quick.empty q75xContractValid q75xCheck
end FreeOrder.FullInfo.Packed.GenFourSmall
