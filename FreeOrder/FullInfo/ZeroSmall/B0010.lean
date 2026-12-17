import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MiddleZero
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenZeroSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q10xRead1 : Source := (Grid.page0.discount.pull 4 0x0)
private theorem q10xRead1Ok : q10xRead1.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x0)
private def q10xRead2 : Source := ((Grid.page0.discount.pull 3 0x60180c0).append 3 (Grid.page512.discount.slice 256 1))
private theorem q10xRead2Ok : q10xRead2.Valid 4 Sample.v :=
  ((Grid.verified0.1.pullFull 3 0x60180c0).append (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q10xRead3 : Source := (Grid.page0.discount.pull 4 0x8040201)
private theorem q10xRead3Ok : q10xRead3.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x8040201)
private def q10xRead4 : Source := ((Grid.page0.discount.pull 3 0x5e574bb).append 3 (Grid.page512.discount.slice 248 1))
private theorem q10xRead4Ok : q10xRead4.Valid 4 Sample.v :=
  ((Grid.verified0.1.pullFull 3 0x5e574bb).append (Grid.verified512.1.slice (i:=248) (m:=1) (by decide +kernel)))
private def q10xRead5 : Source := (Grid.aux0.phi.slice 4 4)
private theorem q10xRead5Ok : q10xRead5.Valid 4 Sample.phi :=
  (Grid.certified0.phi.slice (i:=4) (m:=4) (by decide +kernel))
private def q10xRead6 : Source := (Grid.aux0.dphi.slice 4 4)
private theorem q10xRead6Ok : q10xRead6.Valid 4 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=4) (m:=4) (by decide +kernel))
private def q10xRead7 : Source := (Grid.aux0.dphi.slice 5 4)
private theorem q10xRead7Ok : q10xRead7.Valid 4 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=5) (m:=4) (by decide +kernel))
private def q10xRead8 : Source := (Grid.aux0.phi.pull 4 0xc054200f)
private theorem q10xRead8Ok : q10xRead8.Valid 4 Sample.phi :=
  (Grid.certified0.phi.short 4 0xc054200f (by decide +kernel))
private def q10xRead9 : Source := (Grid.aux0.dphi.pull 4 0xc054200f)
private theorem q10xRead9Ok : q10xRead9.Valid 4 Sample.dphi :=
  (Grid.certified0.dphi.short 4 0xc054200f (by decide +kernel))
private def q10xRead10 : Source := (Grid.aux0.dphi.pull 4 0xc8582210)
private theorem q10xRead10Ok : q10xRead10.Valid 4 Sample.dphi :=
  (Grid.certified0.dphi.short 4 0xc8582210 (by decide +kernel))
private def q10xRead11 : Source := (Grid.aux0.sinc.slice 4 4)
private theorem q10xRead11Ok : q10xRead11.Valid 4 Sample.sinc :=
  (Grid.certified0.sinc.slice (i:=4) (m:=4) (by decide +kernel))
private def q10xRead12 : Source := (Grid.aux0.sinc.pull 4 0xc8582210)
private theorem q10xRead12Ok : q10xRead12.Valid 4 Sample.sinc :=
  (Grid.certified0.sinc.short 4 0xc8582210 (by decide +kernel))
private def q10xRead13 : Source := (Grid.aux0.th.slice 4 4)
private theorem q10xRead13Ok : q10xRead13.Valid 4 Sample.th :=
  (Grid.certified0.th.slice (i:=4) (m:=4) (by decide +kernel))
private def q10xRead14 : Source := (Grid.aux0.th.pull 4 0xc8582210)
private theorem q10xRead14Ok : q10xRead14.Valid 4 Sample.th :=
  (Grid.certified0.th.short 4 0xc8582210 (by decide +kernel))
def q10xInput : Cubes := ⟨⟨⟨packedWord(4,0,288230376151711744,0x0),true⟩,⟨packedWord(4,38,288230427691319296,0x9000000000c000000000000000000000000000),true⟩⟩,⟨⟨packedWord(4,0,288230378350734999,0x0),true⟩,⟨packedWord(4,0,288230382748781511,0x0),true⟩⟩,⟨⟨packedWord(4,39,288231028986740736,0x9000000000a0000000004000000000000000000),true⟩,⟨packedWord(4,39,288231063346479104,0xc00000000100000000008000000000000000000),true⟩⟩,⟨⟨packedWord(4,0,288230376151711744,0x0),true⟩,⟨packedWord(4,39,288230651029618688,0x800000000100000000000000000000000000000),true⟩⟩⟩
def q10xContract : ContractData := ⟨⟨q10xRead1,q10xRead2⟩,⟨⟨packedWord(4,0,288230376151711744,0x0),true⟩,⟨q10xRead1,q10xRead3⟩⟩,⟨⟨packedWord(4,0,288230376151711744,0x0),true⟩,⟨q10xRead1,q10xRead3⟩⟩,⟨packedWord(4,0,288413628089664855,0x0),packedWord(4,0,288780131965737745,0x0)⟩,⟨q10xRead1,q10xRead4⟩,⟨⟨q10xRead5,⟨q10xRead6,q10xRead7⟩⟩,⟨q10xRead8,⟨q10xRead9,q10xRead10⟩⟩⟩,⟨q10xRead11,q10xRead12⟩,⟨q10xRead13,q10xRead14⟩,⟨⟨packedWord(4,0,288231475663339520,0x0),packedWord(4,0,288231475663339520,0x0)⟩,⟨packedWord(4,0,288322002120681355,0x0),packedWord(4,45,288511523626693915,0x8b99c56ce429748a55bcbcc00000000000001ff8cbb8c)⟩,⟨packedWord(4,40,288231475663339520,0x2492492492745d1745d19999999999),packedWord(4,40,288231632736429203,0x30c30c30c375075075078a9622a588)⟩,⟨packedWord(4,0,288230376151711744,0x0),true⟩,⟨packedWord(4,38,288230990797375160,0x97a4d521a1a383fd58d1bf096c6c0000000000),true⟩⟩⟩
theorem q10xContractValid : q10xContract.Valid 4 := ⟨⟨q10xRead1Ok,q10xRead2Ok⟩,⟨q10xRead1Ok,q10xRead3Ok⟩,⟨q10xRead1Ok,q10xRead3Ok⟩,⟨q10xRead1Ok,q10xRead4Ok⟩,⟨⟨q10xRead5Ok,⟨q10xRead6Ok,q10xRead7Ok⟩⟩,⟨q10xRead8Ok,⟨q10xRead9Ok,q10xRead10Ok⟩⟩⟩,⟨q10xRead11Ok,q10xRead12Ok⟩,⟨q10xRead13Ok,q10xRead14Ok⟩⟩
theorem q10xCheck : Quick.ContractData.empty q10xContract 4 .small q10xInput = true := by decide +kernel
theorem q10xDone  : Solved pMiddleZero .small 1 4 q10xInput := Quick.empty q10xContractValid q10xCheck
end FreeOrder.FullInfo.Packed.GenZeroSmall
