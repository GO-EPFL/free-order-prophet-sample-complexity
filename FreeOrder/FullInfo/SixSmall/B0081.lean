import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MidSixPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSixSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q81xRead1 : Source := (Grid.page0.discount.pull 7 0x180000000000)
private theorem q81xRead1Ok : q81xRead1.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x180000000000)
private def q81xRead2 : Source := (((Grid.page0.discount.pull 4 0xc030180c0).append 4 (Grid.page512.discount.slice 64 1)).append 5 ((Grid.page0.discount.slice 384 1).append 1 (Grid.page512.discount.slice 256 1)))
private theorem q81xRead2Ok : q81xRead2.Valid 7 Sample.v :=
  (((Grid.verified0.1.pullFull 4 0xc030180c0).append (Grid.verified512.1.slice (i:=64) (m:=1) (by decide +kernel))).append ((Grid.verified0.1.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel))))
private def q81xRead3 : Source := (Grid.page0.discount.pull 7 0x0)
private theorem q81xRead3Ok : q81xRead3.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x0)
private def q81xRead4 : Source := (Grid.page0.discount.pull 7 0x40201008040201)
private theorem q81xRead4Ok : q81xRead4.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x40201008040201)
private def q81xRead5 : Source := (Grid.page0.discount.pull 7 0xdc000000000)
private theorem q81xRead5Ok : q81xRead5.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0xdc000000000)
private def q81xRead6 : Source := (Grid.page0.discount.pull 7 0x402dd008040201)
private theorem q81xRead6Ok : q81xRead6.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x402dd008040201)
private def q81xRead7 : Source := (Grid.page0.discount.pull 7 0x88000000000)
private theorem q81xRead7Ok : q81xRead7.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x88000000000)
private def q81xRead8 : Source := ((Grid.page0.discount.pull 6 0x1af97728cc7441).append 6 (Grid.page512.discount.slice 58 1))
private theorem q81xRead8Ok : q81xRead8.Valid 7 Sample.v :=
  ((Grid.verified0.1.pullFull 6 0x1af97728cc7441).append (Grid.verified512.1.slice (i:=58) (m:=1) (by decide +kernel)))
private def q81xRead9 : Source := (Grid.aux0.phi.pull 7 0x31550a84d2310a7e)
private theorem q81xRead9Ok : q81xRead9.Valid 7 Sample.phi :=
  (Grid.certified0.phi.short 7 0x31550a84d2310a7e (by decide +kernel))
private def q81xRead10 : Source := (Grid.aux0.dphi.pull 7 0x31550a84d2310a7e)
private theorem q81xRead10Ok : q81xRead10.Valid 7 Sample.dphi :=
  (Grid.certified0.dphi.short 7 0x31550a84d2310a7e (by decide +kernel))
private def q81xRead11 : Source := (Grid.aux0.dphi.pull 7 0x31952a94da350c7f)
private theorem q81xRead11Ok : q81xRead11.Valid 7 Sample.dphi :=
  (Grid.certified0.dphi.short 7 0x31952a94da350c7f (by decide +kernel))
private def q81xRead12 : Source := ((Grid.aux0.phi.pull 6 0x1eef769b0160a7).append 6 (Grid.aux256.phi.slice 26 1))
private theorem q81xRead12Ok : q81xRead12.Valid 7 Sample.phi :=
  ((Grid.certified0.phi.short 6 0x1eef769b0160a7 (by decide +kernel)).append (Grid.certified256.phi.slice (i:=26) (m:=1) (by decide +kernel)))
private def q81xRead13 : Source := ((Grid.aux0.dphi.pull 6 0x1eef769b0160a7).append 6 (Grid.aux256.dphi.slice 26 1))
private theorem q81xRead13Ok : q81xRead13.Valid 7 Sample.dphi :=
  ((Grid.certified0.dphi.short 6 0x1eef769b0160a7 (by decide +kernel)).append (Grid.certified256.dphi.slice (i:=26) (m:=1) (by decide +kernel)))
private def q81xRead14 : Source := ((Grid.aux0.dphi.pull 6 0x1f0f86a30562a8).append 6 (Grid.aux256.dphi.slice 27 1))
private theorem q81xRead14Ok : q81xRead14.Valid 7 Sample.dphi :=
  ((Grid.certified0.dphi.short 6 0x1f0f86a30562a8 (by decide +kernel)).append (Grid.certified256.dphi.slice (i:=27) (m:=1) (by decide +kernel)))
private def q81xRead15 : Source := (Grid.aux0.sinc.pull 7 0x31550a84d2310a7e)
private theorem q81xRead15Ok : q81xRead15.Valid 7 Sample.sinc :=
  (Grid.certified0.sinc.short 7 0x31550a84d2310a7e (by decide +kernel))
private def q81xRead16 : Source := ((Grid.aux0.sinc.pull 6 0x1f0f86a30562a8).append 6 (Grid.aux256.sinc.slice 27 1))
private theorem q81xRead16Ok : q81xRead16.Valid 7 Sample.sinc :=
  ((Grid.certified0.sinc.short 6 0x1f0f86a30562a8 (by decide +kernel)).append (Grid.certified256.sinc.slice (i:=27) (m:=1) (by decide +kernel)))
private def q81xRead17 : Source := (Grid.aux0.th.pull 7 0x31550a84d2310a7e)
private theorem q81xRead17Ok : q81xRead17.Valid 7 Sample.th :=
  (Grid.certified0.th.short 7 0x31550a84d2310a7e (by decide +kernel))
private def q81xRead18 : Source := ((Grid.aux0.th.pull 6 0x1f0f86a30562a8).append 6 (Grid.aux256.th.slice 27 1))
private theorem q81xRead18Ok : q81xRead18.Valid 7 Sample.th :=
  ((Grid.certified0.th.short 6 0x1f0f86a30562a8 (by decide +kernel)).append (Grid.certified256.th.slice (i:=27) (m:=1) (by decide +kernel)))
def q81xInput : Cubes := ⟨⟨⟨packedWord(7,37,288230376151711744,0x18000000000000000000000000000000000000000000000),true⟩,⟨packedWord(7,38,288230427691319296,0x2400000000300000000180000000030000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(7,0,288230436624851271,0x0),true⟩,⟨packedWord(7,0,288230452018014061,0x0),true⟩⟩,⟨⟨packedWord(7,39,288230994627002368,0x140000000018000000003000000000400000000040000000004000000000000000000),true⟩,⟨packedWord(7,39,288231028986740736,0x1a0000000024000000004800000000500000000060000000004000000000000000000),true⟩⟩,⟨⟨packedWord(7,0,288230376151711744,0x0),true⟩,⟨packedWord(7,39,288230651029618688,0x100000000020000000004000000000000000000000000000000000000000000000000),true⟩⟩⟩
def q81xContract : ContractData := ⟨⟨q81xRead1,q81xRead2⟩,⟨⟨packedWord(7,0,288230376151711744,0x0),true⟩,⟨q81xRead3,q81xRead4⟩⟩,⟨⟨packedWord(7,36,288230376151711744,0xdc0000000000000000000000000000000000000000000),true⟩,⟨q81xRead5,q81xRead6⟩⟩,⟨packedWord(7,0,288246311102838836,0x0),packedWord(7,0,288250367272216987,0x0)⟩,⟨q81xRead7,q81xRead8⟩,⟨⟨q81xRead9,⟨q81xRead10,q81xRead11⟩⟩,⟨q81xRead12,⟨q81xRead13,q81xRead14⟩⟩⟩,⟨q81xRead15,q81xRead16⟩,⟨q81xRead17,q81xRead18⟩,⟨⟨packedWord(7,43,288231475663339520,0x48c499aac190000000000000000000000000000000000000000000),packedWord(7,44,288231475663339520,0xe7ca1441cad00000000000000000000000000000000000000000000)⟩,⟨packedWord(7,37,288238343627275237,0x1ef42247850000000000000000000000000000000000000),packedWord(7,40,288240434183408963,0x935fe296cb2e8817eb3264fefbbf5d3287575344000000000001fffa2f2b03fff2c698)⟩,⟨packedWord(7,40,288231475663339520,0x249249249224924924925555555555745d1745d19999999999af286bca1a),packedWord(7,40,288231632736429203,0x30c30c30c330c30c30c34fcace213f75075075078a9622a588a28a28a28a)⟩,⟨packedWord(7,0,288230376151711744,0x0),true⟩,⟨packedWord(7,38,288230975210603781,0x2985cac31b7759094ffddd64253ff451d8955a0a9b52c97b0e7dbe903c000000000),true⟩⟩⟩
theorem q81xContractValid : q81xContract.Valid 7 := ⟨⟨q81xRead1Ok,q81xRead2Ok⟩,⟨q81xRead3Ok,q81xRead4Ok⟩,⟨q81xRead5Ok,q81xRead6Ok⟩,⟨q81xRead7Ok,q81xRead8Ok⟩,⟨⟨q81xRead9Ok,⟨q81xRead10Ok,q81xRead11Ok⟩⟩,⟨q81xRead12Ok,⟨q81xRead13Ok,q81xRead14Ok⟩⟩⟩,⟨q81xRead15Ok,q81xRead16Ok⟩,⟨q81xRead17Ok,q81xRead18Ok⟩⟩
theorem q81xCheck : Quick.ContractData.empty q81xContract 7 .small q81xInput = true := by decide +kernel
theorem q81xDone  : Solved pMidSix .small 1 7 q81xInput := Quick.empty q81xContractValid q81xCheck
end FreeOrder.FullInfo.Packed.GenSixSmall
