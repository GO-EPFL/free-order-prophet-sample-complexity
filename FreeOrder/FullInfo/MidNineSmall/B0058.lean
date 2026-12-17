import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MidNinePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidNineSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q58xRead1 : Source := (Grid.page0.discount.pull 6 0xc06000180)
private theorem q58xRead1Ok : q58xRead1.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0xc06000180)
private def q58xRead2 : Source := (Grid.page512.discount.append 512 Grid.page0.discount)
private theorem q58xRead2Ok : q58xRead2.Valid 1024 Sample.v := (Grid.verified512.1.append Grid.verified0.1)
private def q58xRead3 : Source := (q58xRead2.block 6 0x10003800100010003800040)
private theorem q58xRead3Ok : q58xRead3.Valid 6 Sample.v := (q58xRead2Ok.block (m:=6) (code:=0x10003800100010003800040) (by decide +kernel))
private def q58xRead4 : Source := (Grid.page0.discount.pull 6 0x0)
private theorem q58xRead4Ok : q58xRead4.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x0)
private def q58xRead5 : Source := (Grid.page0.discount.pull 6 0x201008040201)
private theorem q58xRead5Ok : q58xRead5.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x201008040201)
private def q58xRead6 : Source := (Grid.page0.discount.pull 6 0x201000040)
private theorem q58xRead6Ok : q58xRead6.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x201000040)
private def q58xRead7 : Source := (Grid.page0.discount.pull 6 0x201209040241)
private theorem q58xRead7Ok : q58xRead7.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x201209040241)
private def q58xRead8 : Source := (Grid.page0.discount.pull 6 0x3083acfee8ab15)
private theorem q58xRead8Ok : q58xRead8.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x3083acfee8ab15)
private def q58xRead9 : Source := (Grid.aux256.phi.pull 6 0xf64530114542a)
private theorem q58xRead9Ok : q58xRead9.Valid 6 Sample.phi :=
  (Grid.certified256.phi.short 6 0xf64530114542a (by decide +kernel))
private def q58xRead10 : Source := (Grid.aux256.dphi.pull 6 0xf64530114542a)
private theorem q58xRead10Ok : q58xRead10.Valid 6 Sample.dphi :=
  (Grid.certified256.dphi.short 6 0xf64530114542a (by decide +kernel))
private def q58xRead11 : Source := (Grid.aux256.dphi.pull 6 0xf84630918562b)
private theorem q58xRead11Ok : q58xRead11.Valid 6 Sample.dphi :=
  (Grid.certified256.dphi.short 6 0xf84630918562b (by decide +kernel))
private def q58xRead12 : Source := ((Grid.aux256.phi.pull 5 0x807ab4500ae).append 5 (Grid.aux512.phi.slice 61 1))
private theorem q58xRead12Ok : q58xRead12.Valid 6 Sample.phi :=
  ((Grid.certified256.phi.short 5 0x807ab4500ae (by decide +kernel)).append (Grid.certified512.phi.slice (i:=61) (m:=1) (by decide +kernel)))
private def q58xRead13 : Source := ((Grid.aux256.dphi.pull 5 0x807ab4500ae).append 5 (Grid.aux512.dphi.slice 61 1))
private theorem q58xRead13Ok : q58xRead13.Valid 6 Sample.dphi :=
  ((Grid.certified256.dphi.short 5 0x807ab4500ae (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=61) (m:=1) (by decide +kernel)))
private def q58xRead14 : Source := ((Grid.aux256.dphi.pull 5 0x817b34902af).append 5 (Grid.aux512.dphi.slice 62 1))
private theorem q58xRead14Ok : q58xRead14.Valid 6 Sample.dphi :=
  ((Grid.certified256.dphi.short 5 0x817b34902af (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=62) (m:=1) (by decide +kernel)))
private def q58xRead15 : Source := (Grid.aux256.sinc.pull 6 0xf64530114542a)
private theorem q58xRead15Ok : q58xRead15.Valid 6 Sample.sinc :=
  (Grid.certified256.sinc.short 6 0xf64530114542a (by decide +kernel))
private def q58xRead16 : Source := ((Grid.aux256.sinc.pull 5 0x817b34902af).append 5 (Grid.aux512.sinc.slice 62 1))
private theorem q58xRead16Ok : q58xRead16.Valid 6 Sample.sinc :=
  ((Grid.certified256.sinc.short 5 0x817b34902af (by decide +kernel)).append (Grid.certified512.sinc.slice (i:=62) (m:=1) (by decide +kernel)))
private def q58xRead17 : Source := (Grid.aux256.th.pull 6 0xf64530114542a)
private theorem q58xRead17Ok : q58xRead17.Valid 6 Sample.th :=
  (Grid.certified256.th.short 6 0xf64530114542a (by decide +kernel))
private def q58xRead18 : Source := ((Grid.aux256.th.pull 5 0x817b34902af).append 5 (Grid.aux512.th.slice 62 1))
private theorem q58xRead18Ok : q58xRead18.Valid 6 Sample.th :=
  ((Grid.certified256.th.short 5 0x817b34902af (by decide +kernel)).append (Grid.certified512.th.slice (i:=62) (m:=1) (by decide +kernel)))
def q58xInput : Cubes := ⟨⟨⟨packedWord(6,37,288230376151711744,0xc000000006000000000000000001800000000),true⟩,⟨packedWord(6,37,288230479230926848,0x3000000000000000000c000000006000000000000000000c00000000),true⟩⟩,⟨⟨packedWord(6,0,288230492699944288,0x0),true⟩,⟨packedWord(6,0,288230530083339633,0x0),true⟩⟩,⟨⟨packedWord(6,38,288231132065955840,0xc00000000100000000080000000010000000000000000000000000000),true⟩,⟨packedWord(6,39,288231200785432576,0x20000000002000000000400000000040000000000000000000000000000),true⟩⟩,⟨⟨packedWord(6,32,288230410058305902,0xc51016c4c51016c4c51016c4c51016c40000000007aec967),true⟩,⟨packedWord(6,36,288230434048429503,0xf959157fc000000000000000000000000000124e9aac92436c81ea),true⟩⟩⟩
def q58xContract : ContractData := ⟨⟨q58xRead1,q58xRead3⟩,⟨⟨packedWord(6,0,288230376151711744,0x0),true⟩,⟨q58xRead4,q58xRead5⟩⟩,⟨⟨packedWord(6,35,288230376151711744,0x80000000100000000000000000400000000),true⟩,⟨q58xRead6,q58xRead7⟩⟩,⟨packedWord(6,0,288238229806195839,0x0),packedWord(6,0,288240748902917201,0x0)⟩,⟨q58xRead4,q58xRead8⟩,⟨⟨q58xRead9,⟨q58xRead10,q58xRead11⟩⟩,⟨q58xRead12,⟨q58xRead13,q58xRead14⟩⟩⟩,⟨q58xRead15,q58xRead16⟩,⟨q58xRead17,q58xRead18⟩,⟨⟨packedWord(6,0,288231475663339520,0x0),packedWord(6,0,288231475663339520,0x0)⟩,⟨packedWord(6,0,288234302978953779,0x0),packedWord(6,38,288235599479626074,0xc23e9feb74000000000d234ca611788a65866f0fffaec1d604951336f)⟩,⟨packedWord(6,39,288231475663339520,0x24924924924924924924ec4ec4ec4eaaaaaaaaad555555555),packedWord(6,39,288231632736429203,0x30c30c30c32d02d02d02c30c30c30e7e567109fcfcace213f)⟩,⟨packedWord(6,0,288230376151711744,0x0),true⟩,⟨packedWord(6,37,288231049313893080,0x3071aca1cec8d080ca56458869d899927e3338000000000000000000),true⟩⟩⟩
theorem q58xContractValid : q58xContract.Valid 6 := ⟨⟨q58xRead1Ok,q58xRead3Ok⟩,⟨q58xRead4Ok,q58xRead5Ok⟩,⟨q58xRead6Ok,q58xRead7Ok⟩,⟨q58xRead4Ok,q58xRead8Ok⟩,⟨⟨q58xRead9Ok,⟨q58xRead10Ok,q58xRead11Ok⟩⟩,⟨q58xRead12Ok,⟨q58xRead13Ok,q58xRead14Ok⟩⟩⟩,⟨q58xRead15Ok,q58xRead16Ok⟩,⟨q58xRead17Ok,q58xRead18Ok⟩⟩
theorem q58xCheck : Quick.ContractData.empty q58xContract 6 .small q58xInput = true := by decide +kernel
theorem q58xDone  : Solved pMidNine .small 1 6 q58xInput := Quick.empty q58xContractValid q58xCheck
end FreeOrder.FullInfo.Packed.GenMidNineSmall
