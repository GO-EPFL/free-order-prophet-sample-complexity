import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MidSevenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSevenSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q88xRead1 : Source := (Grid.page0.discount.pull 7 0x60)
private theorem q88xRead1Ok : q88xRead1.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x60)
private def q88xRead2 : Source := ((Grid.page0.discount.pull 4 0x6030180c0).append 4 (Grid.page512.discount.pull 3 0x4020100))
private theorem q88xRead2Ok : q88xRead2.Valid 7 Sample.v :=
  ((Grid.verified0.1.pullFull 4 0x6030180c0).append (Grid.verified512.1.pullFull 3 0x4020100))
private def q88xRead3 : Source := (Grid.page0.discount.pull 7 0x0)
private theorem q88xRead3Ok : q88xRead3.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x0)
private def q88xRead4 : Source := (Grid.page0.discount.pull 7 0x40201008040201)
private theorem q88xRead4Ok : q88xRead4.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x40201008040201)
private def q88xRead5 : Source := ((Grid.page0.discount.pull 4 0x78604225).append 4 (Grid.page512.discount.pull 3 0x20342c))
private theorem q88xRead5Ok : q88xRead5.Valid 7 Sample.v :=
  ((Grid.verified0.1.pullFull 4 0x78604225).append (Grid.verified512.1.pullFull 3 0x20342c))
private def q88xRead6 : Source := (Grid.aux0.phi.pull 7 0x3ddcad35829d3c9a)
private theorem q88xRead6Ok : q88xRead6.Valid 7 Sample.phi :=
  (Grid.certified0.phi.short 7 0x3ddcad35829d3c9a (by decide +kernel))
private def q88xRead7 : Source := (Grid.aux0.dphi.pull 7 0x3ddcad35829d3c9a)
private theorem q88xRead7Ok : q88xRead7.Valid 7 Sample.dphi :=
  (Grid.certified0.dphi.short 7 0x3ddcad35829d3c9a (by decide +kernel))
private def q88xRead8 : Source := (Grid.aux0.dphi.pull 7 0x3e1ccd458aa13e9b)
private theorem q88xRead8Ok : q88xRead8.Valid 7 Sample.dphi :=
  (Grid.certified0.dphi.short 7 0x3e1ccd458aa13e9b (by decide +kernel))
private def q88xRead9 : Source := ((Grid.aux0.phi.pull 4 0x6030180c0).append 4 (Grid.aux256.phi.pull 3 0x170601a))
private theorem q88xRead9Ok : q88xRead9.Valid 7 Sample.phi :=
  ((Grid.certified0.phi.short 4 0x6030180c0 (by decide +kernel)).append (Grid.certified256.phi.short 3 0x170601a (by decide +kernel)))
private def q88xRead10 : Source := ((Grid.aux0.dphi.pull 4 0x6030180c0).append 4 (Grid.aux256.dphi.pull 3 0x170601a))
private theorem q88xRead10Ok : q88xRead10.Valid 7 Sample.dphi :=
  ((Grid.certified0.dphi.short 4 0x6030180c0 (by decide +kernel)).append (Grid.certified256.dphi.short 3 0x170601a (by decide +kernel)))
private def q88xRead11 : Source := ((Grid.aux0.dphi.pull 4 0x60b0582c1).append 4 (Grid.aux256.dphi.pull 3 0x174621b))
private theorem q88xRead11Ok : q88xRead11.Valid 7 Sample.dphi :=
  ((Grid.certified0.dphi.short 4 0x60b0582c1 (by decide +kernel)).append (Grid.certified256.dphi.short 3 0x174621b (by decide +kernel)))
private def q88xRead12 : Source := (Grid.aux0.sinc.pull 7 0x3ddcad35829d3c9a)
private theorem q88xRead12Ok : q88xRead12.Valid 7 Sample.sinc :=
  (Grid.certified0.sinc.short 7 0x3ddcad35829d3c9a (by decide +kernel))
private def q88xRead13 : Source := ((Grid.aux0.sinc.pull 4 0x60b0582c1).append 4 (Grid.aux256.sinc.pull 3 0x174621b))
private theorem q88xRead13Ok : q88xRead13.Valid 7 Sample.sinc :=
  ((Grid.certified0.sinc.short 4 0x60b0582c1 (by decide +kernel)).append (Grid.certified256.sinc.short 3 0x174621b (by decide +kernel)))
private def q88xRead14 : Source := (Grid.aux0.th.pull 7 0x3ddcad35829d3c9a)
private theorem q88xRead14Ok : q88xRead14.Valid 7 Sample.th :=
  (Grid.certified0.th.short 7 0x3ddcad35829d3c9a (by decide +kernel))
private def q88xRead15 : Source := ((Grid.aux0.th.pull 4 0x60b0582c1).append 4 (Grid.aux256.th.pull 3 0x174621b))
private theorem q88xRead15Ok : q88xRead15.Valid 7 Sample.th :=
  ((Grid.certified0.th.short 4 0x60b0582c1 (by decide +kernel)).append (Grid.certified256.th.short 3 0x174621b (by decide +kernel)))
def q88xInput : Cubes := ⟨⟨⟨packedWord(7,35,288230376151711744,0x600000000),true⟩,⟨packedWord(7,38,288230427691319296,0x2400000000900000000240000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(7,0,288230452018014060,0x0),true⟩,⟨packedWord(7,0,288230469610200105,0x0),true⟩⟩,⟨⟨packedWord(7,39,288230977447133184,0x150000000022000000003400000000280000000030000000002000000000000000000),true⟩,⟨packedWord(7,39,288230994627002368,0x1c0000000028000000004000000000400000000040000000004000000000000000000),true⟩⟩,⟨⟨packedWord(7,0,288230376151711744,0x0),true⟩,⟨packedWord(7,39,288230651029618688,0x100000000020000000004000000000000000000000000000000000000000000000000),true⟩⟩⟩
def q88xContract : ContractData := ⟨⟨q88xRead1,q88xRead2⟩,⟨⟨packedWord(7,0,288230376151711744,0x0),true⟩,⟨q88xRead3,q88xRead4⟩⟩,⟨⟨packedWord(7,0,288230376151711744,0x0),true⟩,⟨q88xRead3,q88xRead4⟩⟩,⟨packedWord(7,0,288243311582626750,0x0),packedWord(7,0,288246311102839047,0x0)⟩,⟨q88xRead3,q88xRead5⟩,⟨⟨q88xRead6,⟨q88xRead7,q88xRead8⟩⟩,⟨q88xRead9,⟨q88xRead10,q88xRead11⟩⟩⟩,⟨q88xRead12,q88xRead13⟩,⟨q88xRead14,q88xRead15⟩,⟨⟨packedWord(7,0,288231475663339520,0x0),packedWord(7,0,288231475663339520,0x0)⟩,⟨packedWord(7,0,288236843867169212,0x0),packedWord(7,39,288238358566290124,0x1c91ae30443b2139da26fa3de531e4000000000007fffc39581fffeb0a004fffc843d)⟩,⟨packedWord(7,40,288231475663339520,0x24924924923b13b13b1378d4fdf3a99999999999af286bca1ac71c71c71c),packedWord(7,40,288231632736429203,0x168168168130c30c30c375075075078a9622a588a28a28a28aaf8af8af8b)⟩,⟨packedWord(7,0,288230376151711744,0x0),true⟩,⟨packedWord(7,38,288230959221469157,0x2d3c43d4268632b7fbddb64e274f835bb2c6a3c75788f1180ee0e233e0000000000),true⟩⟩⟩
theorem q88xContractValid : q88xContract.Valid 7 := ⟨⟨q88xRead1Ok,q88xRead2Ok⟩,⟨q88xRead3Ok,q88xRead4Ok⟩,⟨q88xRead3Ok,q88xRead4Ok⟩,⟨q88xRead3Ok,q88xRead5Ok⟩,⟨⟨q88xRead6Ok,⟨q88xRead7Ok,q88xRead8Ok⟩⟩,⟨q88xRead9Ok,⟨q88xRead10Ok,q88xRead11Ok⟩⟩⟩,⟨q88xRead12Ok,q88xRead13Ok⟩,⟨q88xRead14Ok,q88xRead15Ok⟩⟩
theorem q88xCheck : Quick.ContractData.empty q88xContract 7 .small q88xInput = true := by decide +kernel
theorem q88xDone  : Solved pMidSeven .small 1 7 q88xInput := Quick.empty q88xContractValid q88xCheck
end FreeOrder.FullInfo.Packed.GenSevenSmall
