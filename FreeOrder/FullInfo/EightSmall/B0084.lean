import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MidEightPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenEightSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q84xRead1 : Source := (Grid.page0.discount.pull 5 0x180)
private theorem q84xRead1Ok : q84xRead1.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x180)
private def q84xRead2 : Source := (((Grid.page512.discount.slice 64 1).append 1 (Grid.page0.discount.slice 384 1)).append 2 (Grid.page512.discount.pull 3 0x4020100))
private theorem q84xRead2Ok : q84xRead2.Valid 5 Sample.v :=
  (((Grid.verified512.1.slice (i:=64) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=384) (m:=1) (by decide +kernel))).append (Grid.verified512.1.pullFull 3 0x4020100))
private def q84xRead3 : Source := (Grid.page0.discount.pull 5 0x0)
private theorem q84xRead3Ok : q84xRead3.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x0)
private def q84xRead4 : Source := (Grid.page0.discount.pull 5 0x1008040201)
private theorem q84xRead4Ok : q84xRead4.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x1008040201)
private def q84xRead5 : Source := (Grid.page0.discount.pull 5 0x89)
private theorem q84xRead5Ok : q84xRead5.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x89)
private def q84xRead6 : Source := (Grid.page0.discount.pull 5 0x100804028a)
private theorem q84xRead6Ok : q84xRead6.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x100804028a)
private def q84xRead7 : Source := (Grid.page0.discount.pull 5 0x3a)
private theorem q84xRead7Ok : q84xRead7.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x3a)
private def q84xRead8 : Source := (Grid.page0.discount.pull 5 0x1cff2fe92150)
private theorem q84xRead8Ok : q84xRead8.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x1cff2fe92150)
private def q84xRead9 : Source := ((Grid.aux0.phi.pull 2 0x1deef).append 2 (Grid.aux256.phi.pull 3 0xc03405))
private theorem q84xRead9Ok : q84xRead9.Valid 5 Sample.phi :=
  ((Grid.certified0.phi.short 2 0x1deef (by decide +kernel)).append (Grid.certified256.phi.short 3 0xc03405 (by decide +kernel)))
private def q84xRead10 : Source := ((Grid.aux0.dphi.pull 2 0x1deef).append 2 (Grid.aux256.dphi.pull 3 0xc03405))
private theorem q84xRead10Ok : q84xRead10.Valid 5 Sample.dphi :=
  ((Grid.certified0.dphi.short 2 0x1deef (by decide +kernel)).append (Grid.certified256.dphi.short 3 0xc03405 (by decide +kernel)))
private def q84xRead11 : Source := ((Grid.aux0.dphi.pull 2 0x1e0f0).append 2 (Grid.aux256.dphi.pull 3 0xc43606))
private theorem q84xRead11Ok : q84xRead11.Valid 5 Sample.dphi :=
  ((Grid.certified0.dphi.short 2 0x1e0f0 (by decide +kernel)).append (Grid.certified256.dphi.short 3 0xc43606 (by decide +kernel)))
private def q84xRead12 : Source := (Grid.aux256.phi.pull 5 0xb23d9808a45)
private theorem q84xRead12Ok : q84xRead12.Valid 5 Sample.phi :=
  (Grid.certified256.phi.short 5 0xb23d9808a45 (by decide +kernel))
private def q84xRead13 : Source := (Grid.aux256.dphi.pull 5 0xb23d9808a45)
private theorem q84xRead13Ok : q84xRead13.Valid 5 Sample.dphi :=
  (Grid.certified256.dphi.short 5 0xb23d9808a45 (by decide +kernel))
private def q84xRead14 : Source := (Grid.aux256.dphi.pull 5 0xb33e1848c46)
private theorem q84xRead14Ok : q84xRead14.Valid 5 Sample.dphi :=
  (Grid.certified256.dphi.short 5 0xb33e1848c46 (by decide +kernel))
private def q84xRead15 : Source := ((Grid.aux0.sinc.pull 2 0x1deef).append 2 (Grid.aux256.sinc.pull 3 0xc03405))
private theorem q84xRead15Ok : q84xRead15.Valid 5 Sample.sinc :=
  ((Grid.certified0.sinc.short 2 0x1deef (by decide +kernel)).append (Grid.certified256.sinc.short 3 0xc03405 (by decide +kernel)))
private def q84xRead16 : Source := (Grid.aux256.sinc.pull 5 0xb33e1848c46)
private theorem q84xRead16Ok : q84xRead16.Valid 5 Sample.sinc :=
  (Grid.certified256.sinc.short 5 0xb33e1848c46 (by decide +kernel))
private def q84xRead17 : Source := ((Grid.aux0.th.pull 2 0x1deef).append 2 (Grid.aux256.th.pull 3 0xc03405))
private theorem q84xRead17Ok : q84xRead17.Valid 5 Sample.th :=
  ((Grid.certified0.th.short 2 0x1deef (by decide +kernel)).append (Grid.certified256.th.short 3 0xc03405 (by decide +kernel)))
private def q84xRead18 : Source := (Grid.aux256.th.pull 5 0xb33e1848c46)
private theorem q84xRead18Ok : q84xRead18.Valid 5 Sample.th :=
  (Grid.certified256.th.short 5 0xb33e1848c46 (by decide +kernel))
def q84xInput : Cubes := ⟨⟨⟨packedWord(5,37,288230376151711744,0x1800000000),true⟩,⟨packedWord(5,37,288230479230926848,0x1800000000c000000006000000000000000000c00000000),true⟩⟩,⟨⟨packedWord(5,0,288230469610200104,0x0),true⟩,⟨packedWord(5,0,288230492699944289,0x0),true⟩⟩,⟨⟨packedWord(5,38,288231132065955840,0x300000000080000000010000000000000000000000000000),true⟩,⟨packedWord(5,39,288231200785432576,0x4000000000400000000040000000000000000000000000000),true⟩⟩,⟨⟨packedWord(5,0,288230376151711744,0x0),true⟩,⟨packedWord(5,39,288230651029618688,0x4000000000800000000100000000000000000000000000000),true⟩⟩⟩
def q84xContract : ContractData := ⟨⟨q84xRead1,q84xRead2⟩,⟨⟨packedWord(5,0,288230376151711744,0x0),true⟩,⟨q84xRead3,q84xRead4⟩⟩,⟨⟨packedWord(5,36,288230376151711744,0x890000000),true⟩,⟨q84xRead5,q84xRead6⟩⟩,⟨packedWord(5,0,288240748902917111,0x0),packedWord(5,0,288243311582626889,0x0)⟩,⟨q84xRead7,q84xRead8⟩,⟨⟨q84xRead9,⟨q84xRead10,q84xRead11⟩⟩,⟨q84xRead12,⟨q84xRead13,q84xRead14⟩⟩⟩,⟨q84xRead15,q84xRead16⟩,⟨q84xRead17,q84xRead18⟩,⟨⟨packedWord(5,43,288231475663339520,0x598eb56f90c),packedWord(5,46,288231475663339520,0x22971073ef01)⟩,⟨packedWord(5,36,288235562527314405,0x89a875b06),packedWord(5,39,288236958050945542,0x3a8011dcaa7cf949f1d509e39d1dd40000000002343170c62)⟩,⟨packedWord(5,39,288231475663339520,0x4924924924ec4ec4ec4eaaaaaaaaad555555555),packedWord(5,39,288231632736429203,0x2d02d02d02c30c30c30e7e567109fcfcace213f)⟩,⟨packedWord(5,0,288230376151711744,0x0),true⟩,⟨packedWord(5,37,288231049366836472,0x183b9203fd64657748e19956b8fe4000000000000000000),true⟩⟩⟩
theorem q84xContractValid : q84xContract.Valid 5 := ⟨⟨q84xRead1Ok,q84xRead2Ok⟩,⟨q84xRead3Ok,q84xRead4Ok⟩,⟨q84xRead5Ok,q84xRead6Ok⟩,⟨q84xRead7Ok,q84xRead8Ok⟩,⟨⟨q84xRead9Ok,⟨q84xRead10Ok,q84xRead11Ok⟩⟩,⟨q84xRead12Ok,⟨q84xRead13Ok,q84xRead14Ok⟩⟩⟩,⟨q84xRead15Ok,q84xRead16Ok⟩,⟨q84xRead17Ok,q84xRead18Ok⟩⟩
theorem q84xCheck : Quick.ContractData.empty q84xContract 5 .small q84xInput = true := by decide +kernel
theorem q84xDone  : Solved pMidEight .small 1 5 q84xInput := Quick.empty q84xContractValid q84xCheck
end FreeOrder.FullInfo.Packed.GenEightSmall
