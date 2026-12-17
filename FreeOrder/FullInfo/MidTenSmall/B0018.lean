import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MidTenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidTenSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q18xRead1 : Source := (Grid.page0.discount.pull 3 0xc0)
private theorem q18xRead1Ok : q18xRead1.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0xc0)
private def q18xRead2 : Source := ((Grid.page0.discount.pull 2 0x30180).append 2 (Grid.page512.discount.slice 256 1))
private theorem q18xRead2Ok : q18xRead2.Valid 3 Sample.v :=
  ((Grid.verified0.1.pullFull 2 0x30180).append (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q18xRead3 : Source := (Grid.page0.discount.pull 3 0x0)
private theorem q18xRead3Ok : q18xRead3.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x0)
private def q18xRead4 : Source := (Grid.page0.discount.pull 3 0x40201)
private theorem q18xRead4Ok : q18xRead4.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x40201)
private def q18xRead5 : Source := (Grid.page0.discount.pull 3 0x428322b)
private theorem q18xRead5Ok : q18xRead5.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x428322b)
private def q18xRead6 : Source := (Grid.aux256.phi.pull 3 0x3d4cc54)
private theorem q18xRead6Ok : q18xRead6.Valid 3 Sample.phi :=
  (Grid.certified256.phi.short 3 0x3d4cc54 (by decide +kernel))
private def q18xRead7 : Source := (Grid.aux256.dphi.pull 3 0x3d4cc54)
private theorem q18xRead7Ok : q18xRead7.Valid 3 Sample.dphi :=
  (Grid.certified256.dphi.short 3 0x3d4cc54 (by decide +kernel))
private def q18xRead8 : Source := (Grid.aux256.dphi.pull 3 0x3d8ce55)
private theorem q18xRead8Ok : q18xRead8.Valid 3 Sample.dphi :=
  (Grid.certified256.dphi.short 3 0x3d8ce55 (by decide +kernel))
private def q18xRead9 : Source := ((Grid.aux256.phi.pull 2 0x10080).append 2 (Grid.aux768.phi.slice 0 1))
private theorem q18xRead9Ok : q18xRead9.Valid 3 Sample.phi :=
  ((Grid.certified256.phi.short 2 0x10080 (by decide +kernel)).append (Grid.certified768.phi.slice (i:=0) (m:=1) (by decide +kernel)))
private def q18xRead10 : Source := ((Grid.aux256.dphi.pull 2 0x10080).append 2 (Grid.aux768.dphi.slice 0 1))
private theorem q18xRead10Ok : q18xRead10.Valid 3 Sample.dphi :=
  ((Grid.certified256.dphi.short 2 0x10080 (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=0) (m:=1) (by decide +kernel)))
private def q18xRead11 : Source := ((Grid.aux256.dphi.pull 2 0x10281).append 2 (Grid.aux768.dphi.slice 1 1))
private theorem q18xRead11Ok : q18xRead11.Valid 3 Sample.dphi :=
  ((Grid.certified256.dphi.short 2 0x10281 (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=1) (m:=1) (by decide +kernel)))
private def q18xRead12 : Source := (Grid.aux256.sinc.pull 3 0x3d4cc54)
private theorem q18xRead12Ok : q18xRead12.Valid 3 Sample.sinc :=
  (Grid.certified256.sinc.short 3 0x3d4cc54 (by decide +kernel))
private def q18xRead13 : Source := ((Grid.aux256.sinc.pull 2 0x10281).append 2 (Grid.aux768.sinc.slice 1 1))
private theorem q18xRead13Ok : q18xRead13.Valid 3 Sample.sinc :=
  ((Grid.certified256.sinc.short 2 0x10281 (by decide +kernel)).append (Grid.certified768.sinc.slice (i:=1) (m:=1) (by decide +kernel)))
private def q18xRead14 : Source := (Grid.aux256.th.pull 3 0x3d4cc54)
private theorem q18xRead14Ok : q18xRead14.Valid 3 Sample.th :=
  (Grid.certified256.th.short 3 0x3d4cc54 (by decide +kernel))
private def q18xRead15 : Source := ((Grid.aux256.th.pull 2 0x10281).append 2 (Grid.aux768.th.slice 1 1))
private theorem q18xRead15Ok : q18xRead15.Valid 3 Sample.th :=
  ((Grid.certified256.th.short 2 0x10281 (by decide +kernel)).append (Grid.certified768.th.slice (i:=1) (m:=1) (by decide +kernel)))
def q18xInput : Cubes := ⟨⟨⟨packedWord(3,36,288230376151711744,0xc00000000),true⟩,⟨packedWord(3,37,288230479230926848,0x6000000000000000000000000000),true⟩⟩,⟨⟨packedWord(3,0,288230530083339632,0x0),true⟩,⟨packedWord(3,0,288230596054037300,0x0),true⟩⟩,⟨⟨packedWord(3,39,288231028986740736,0x120000000004000000000000000000),true⟩,⟨packedWord(3,39,288231063346479104,0x180000000010000000000000000000),true⟩⟩,⟨⟨packedWord(3,34,288230416626110939,0x21e701d7e08d9b449c00000000),true⟩,⟨packedWord(3,37,288230432439102761,0x3fa55f1342796d025ec000000000),true⟩⟩⟩
def q18xContract : ContractData := ⟨⟨q18xRead1,q18xRead2⟩,⟨⟨packedWord(3,0,288230376151711744,0x0),true⟩,⟨q18xRead3,q18xRead4⟩⟩,⟨⟨packedWord(3,0,288230376151711744,0x0),true⟩,⟨q18xRead3,q18xRead4⟩⟩,⟨packedWord(3,0,288235873709850604,0x0),packedWord(3,0,288238229806195891,0x0)⟩,⟨q18xRead3,q18xRead5⟩,⟨⟨q18xRead6,⟨q18xRead7,q18xRead8⟩⟩,⟨q18xRead9,⟨q18xRead10,q18xRead11⟩⟩⟩,⟨q18xRead12,q18xRead13⟩,⟨q18xRead14,q18xRead15⟩,⟨⟨packedWord(3,0,288231475663339520,0x0),packedWord(3,0,288231475663339520,0x0)⟩,⟨packedWord(3,0,288233124930781167,0x0),packedWord(3,37,288234315250270170,0x6b6302e5040000000001fffd892b)⟩,⟨packedWord(3,40,288231475663339520,0x7e4b17e4aa9999999999),packedWord(3,40,288231632736429203,0x75075075078a9622a588)⟩,⟨packedWord(3,0,288230376151711744,0x0),true⟩,⟨packedWord(3,38,288230990621033327,0x25d6df09f8141135f0f4000000000),true⟩⟩⟩
theorem q18xContractValid : q18xContract.Valid 3 := ⟨⟨q18xRead1Ok,q18xRead2Ok⟩,⟨q18xRead3Ok,q18xRead4Ok⟩,⟨q18xRead3Ok,q18xRead4Ok⟩,⟨q18xRead3Ok,q18xRead5Ok⟩,⟨⟨q18xRead6Ok,⟨q18xRead7Ok,q18xRead8Ok⟩⟩,⟨q18xRead9Ok,⟨q18xRead10Ok,q18xRead11Ok⟩⟩⟩,⟨q18xRead12Ok,q18xRead13Ok⟩,⟨q18xRead14Ok,q18xRead15Ok⟩⟩
theorem q18xCheck : Quick.ContractData.empty q18xContract 3 .small q18xInput = true := by decide +kernel
theorem q18xDone  : Solved pMidTen .small 1 3 q18xInput := Quick.empty q18xContractValid q18xCheck
end FreeOrder.FullInfo.Packed.GenMidTenSmall
