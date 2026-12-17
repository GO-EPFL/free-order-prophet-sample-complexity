import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MidFivePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFiveSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q68xRead1 : Source := (Grid.page0.discount.pull 8 0x30000000000000)
private theorem q68xRead1Ok : q68xRead1.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x30000000000000)
private def q68xRead2 : Source := (((Grid.page0.discount.pull 5 0x180c0600c060).append 5 (Grid.page512.discount.slice 256 1)).append 6 ((Grid.page0.discount.slice 384 1).append 1 (Grid.page512.discount.slice 256 1)))
private theorem q68xRead2Ok : q68xRead2.Valid 8 Sample.v :=
  (((Grid.verified0.1.pullFull 5 0x180c0600c060).append (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel))).append ((Grid.verified0.1.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel))))
private def q68xRead3 : Source := (Grid.page0.discount.pull 8 0x0)
private theorem q68xRead3Ok : q68xRead3.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x0)
private def q68xRead4 : Source := (Grid.page0.discount.pull 8 0x8040201008040201)
private theorem q68xRead4Ok : q68xRead4.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x8040201008040201)
private def q68xRead5 : Source := (Grid.page0.discount.pull 8 0x1f800000000000)
private theorem q68xRead5Ok : q68xRead5.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x1f800000000000)
private def q68xRead6 : Source := (Grid.page0.discount.pull 8 0x805fa01008040201)
private theorem q68xRead6Ok : q68xRead6.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x805fa01008040201)
private def q68xRead7 : Source := (Grid.page0.discount.pull 8 0x17400000000000)
private theorem q68xRead7Ok : q68xRead7.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x17400000000000)
private def q68xRead8 : Source := (((Grid.page0.discount.pull 5 0x10987c500204).append 5 (Grid.page512.discount.slice 116 1)).append 6 ((Grid.page0.discount.slice 254 1).append 1 (Grid.page512.discount.slice 105 1)))
private theorem q68xRead8Ok : q68xRead8.Valid 8 Sample.v :=
  (((Grid.verified0.1.pullFull 5 0x10987c500204).append (Grid.verified512.1.slice (i:=116) (m:=1) (by decide +kernel))).append ((Grid.verified0.1.slice (i:=254) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=105) (m:=1) (by decide +kernel))))
private def q68xRead9 : Source := (Grid.aux0.phi.pull 8 0x4b2051676381acbc5b)
private theorem q68xRead9Ok : q68xRead9.Valid 8 Sample.phi :=
  (Grid.certified0.phi.short 8 0x4b2051676381acbc5b (by decide +kernel))
private def q68xRead10 : Source := (Grid.aux0.dphi.pull 8 0x4b2051676381acbc5b)
private theorem q68xRead10Ok : q68xRead10.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x4b2051676381acbc5b (by decide +kernel))
private def q68xRead11 : Source := (Grid.aux0.dphi.pull 8 0x4ba091877389b0be5c)
private theorem q68xRead11Ok : q68xRead11.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x4ba091877389b0be5c (by decide +kernel))
private def q68xRead12 : Source := (Grid.aux0.phi.pull 8 0x70b158aa84d24cc060)
private theorem q68xRead12Ok : q68xRead12.Valid 8 Sample.phi :=
  (Grid.certified0.phi.short 8 0x70b158aa84d24cc060 (by decide +kernel))
private def q68xRead13 : Source := (Grid.aux0.dphi.pull 8 0x70b158aa84d24cc060)
private theorem q68xRead13Ok : q68xRead13.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x70b158aa84d24cc060 (by decide +kernel))
private def q68xRead14 : Source := (Grid.aux0.dphi.pull 8 0x713198ca94da50c261)
private theorem q68xRead14Ok : q68xRead14.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x713198ca94da50c261 (by decide +kernel))
private def q68xRead15 : Source := (Grid.aux0.sinc.pull 8 0x4b2051676381acbc5b)
private theorem q68xRead15Ok : q68xRead15.Valid 8 Sample.sinc :=
  (Grid.certified0.sinc.short 8 0x4b2051676381acbc5b (by decide +kernel))
private def q68xRead16 : Source := (Grid.aux0.sinc.pull 8 0x713198ca94da50c261)
private theorem q68xRead16Ok : q68xRead16.Valid 8 Sample.sinc :=
  (Grid.certified0.sinc.short 8 0x713198ca94da50c261 (by decide +kernel))
private def q68xRead17 : Source := (Grid.aux0.th.pull 8 0x4b2051676381acbc5b)
private theorem q68xRead17Ok : q68xRead17.Valid 8 Sample.th :=
  (Grid.certified0.th.short 8 0x4b2051676381acbc5b (by decide +kernel))
private def q68xRead18 : Source := (Grid.aux0.th.pull 8 0x713198ca94da50c261)
private theorem q68xRead18Ok : q68xRead18.Valid 8 Sample.th :=
  (Grid.certified0.th.short 8 0x713198ca94da50c261 (by decide +kernel))
def q68xInput : Cubes := ⟨⟨⟨packedWord(8,37,288230376151711744,0x30000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(8,38,288230401921515520,0xa800000001200000000a80000000120000000048000000012000000000000000000000000000),true⟩⟩,⟨⟨packedWord(8,0,288230422331200110,0x0),true⟩,⟨packedWord(8,0,288230436624851272,0x0),true⟩⟩,⟨⟨packedWord(8,39,288230960267264000,0xb000000000e0000000024000000002800000000400000000060000000002000000000000000000),true⟩,⟨packedWord(8,39,288230977447133184,0xe8000000015000000002a000000003400000000480000000070000000002000000000000000000),true⟩⟩,⟨⟨packedWord(8,0,288230376151711744,0x0),true⟩,⟨packedWord(8,39,288230444871188480,0xe000000001c00000000380000000030000000006000000000c0000000000000000000000000000),true⟩⟩⟩
def q68xContract : ContractData := ⟨⟨q68xRead1,q68xRead2⟩,⟨⟨packedWord(8,0,288230376151711744,0x0),true⟩,⟨q68xRead3,q68xRead4⟩⟩,⟨⟨packedWord(8,36,288230376151711744,0xfc0000000000000000000000000000000000000000000000000000),true⟩,⟨q68xRead5,q68xRead6⟩⟩,⟨packedWord(8,0,288250367272216656,0x0),packedWord(8,0,288256554999992461,0x0)⟩,⟨q68xRead7,q68xRead8⟩,⟨⟨q68xRead9,⟨q68xRead10,q68xRead11⟩⟩,⟨q68xRead12,⟨q68xRead13,q68xRead14⟩⟩⟩,⟨q68xRead15,q68xRead16⟩,⟨q68xRead17,q68xRead18⟩,⟨⟨packedWord(8,42,288231475663339520,0xb245bb93ff40000000000000000000000000000000000000000000000000000),packedWord(8,44,288231475663339520,0xa776d0739c90000000000000000000000000000000000000000000000000000000)⟩,⟨packedWord(8,38,288240371711964117,0xd453a94b3c00000000000000000000000000000000000000000000000),packedWord(8,40,288243468643851081,0xe490e09cf65e1cbbf494e88afa7f77621bb21067641b23e692661a923f56000000000000fffe921a)⟩,⟨packedWord(8,40,288231475663339520,0x249249249224924924925555555555745d1745d18618618618cac0831253d41d41d41d),packedWord(8,40,288231632736429203,0x30c30c30c316816816814fcace213f61861861867507507507af8af8af8bbd4f98bd4f)⟩,⟨packedWord(8,0,288230376151711744,0x0),true⟩,⟨packedWord(8,38,288230951088282074,0xbc95e233ee3754ee7fe8dd4143b656e6298e6940e73235e0cc680b8ac056f799234000000000),true⟩⟩⟩
theorem q68xContractValid : q68xContract.Valid 8 := ⟨⟨q68xRead1Ok,q68xRead2Ok⟩,⟨q68xRead3Ok,q68xRead4Ok⟩,⟨q68xRead5Ok,q68xRead6Ok⟩,⟨q68xRead7Ok,q68xRead8Ok⟩,⟨⟨q68xRead9Ok,⟨q68xRead10Ok,q68xRead11Ok⟩⟩,⟨q68xRead12Ok,⟨q68xRead13Ok,q68xRead14Ok⟩⟩⟩,⟨q68xRead15Ok,q68xRead16Ok⟩,⟨q68xRead17Ok,q68xRead18Ok⟩⟩
theorem q68xCheck : Quick.ContractData.empty q68xContract 8 .small q68xInput = true := by decide +kernel
theorem q68xDone  : Solved pMidFive .small 1 8 q68xInput := Quick.empty q68xContractValid q68xCheck
end FreeOrder.FullInfo.Packed.GenFiveSmall
