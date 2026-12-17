import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile62976
import FreeOrder.FullInfo.HighGrid.Tile69120
import FreeOrder.FullInfo.HighGrid.Tile75264
import FreeOrder.FullInfo.HighGrid.Tile81408
import FreeOrder.FullInfo.HighGrid.Tile87552
import FreeOrder.FullInfo.HighGrid.Tile93696
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page30
import FreeOrder.FullInfo.PriceGrid.Page33
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.PriceGrid.Page39
import FreeOrder.FullInfo.PriceGrid.Page42
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.MidEightPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenEightLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q304xRead1 : Source := (((Grid.page61440.discount.append 512 Grid.page67584.discount).append 1024 (Grid.page73728.discount.append 512 Grid.page79872.discount)).append 2048 (Grid.page86016.discount.append 512 Grid.page92160.discount))
private theorem q304xRead1Ok : q304xRead1.Valid 3072 Sample.v := (((Grid.verified61440.1.append Grid.verified67584.1).append (Grid.verified73728.1.append Grid.verified79872.1)).append (Grid.verified86016.1.append Grid.verified92160.1))
private def q304xRead2 : Source := (q304xRead1.block 31 0xa00080006000400020000000a00080006000400020000000a00080006000400020000000a00080006000400020000000a00080006000400020000000000)
private theorem q304xRead2Ok : q304xRead2.Valid 31 Sample.v := (q304xRead1Ok.block (m:=31) (code:=0xa00080006000400020000000a00080006000400020000000a00080006000400020000000a00080006000400020000000a00080006000400020000000000) (by decide +kernel))
private def q304xRead3 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 (Grid.page92160.discount.append 512 Grid.page98304.discount))
private theorem q304xRead3Ok : q304xRead3.Valid 3072 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append (Grid.verified92160.1.append Grid.verified98304.1))
private def q304xRead4 : Source := (q304xRead3.block 31 0xa00080006000400020000000a00080006000400020000000a00080006000400020000000a00080006000400020000000a00080006000400020000000000)
private theorem q304xRead4Ok : q304xRead4.Valid 31 Sample.v := (q304xRead3Ok.block (m:=31) (code:=0xa00080006000400020000000a00080006000400020000000a00080006000400020000000a00080006000400020000000a00080006000400020000000000) (by decide +kernel))
private def q304xRead5 : Source := (Grid.page0.discount.pull 31 0x2d56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab5)
private theorem q304xRead5Ok : q304xRead5.Valid 31 Sample.v :=
  (Grid.verified0.1.pullFull 31 0x2d56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab55aad56ab5)
private def q304xRead6 : Source := (Grid.page0.discount.pull 31 0x2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb6)
private theorem q304xRead6Ok : q304xRead6.Valid 31 Sample.v :=
  (Grid.verified0.1.pullFull 31 0x2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb65b2d96cb6)
private def q304xRead7 : Source := (Grid.page4096.discount.pull 31 0x7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4)
private theorem q304xRead7Ok : q304xRead7.Valid 31 Sample.v :=
  (Grid.verified4096.1.pullFull 31 0x7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4)
private def q304xRead8 : Source := (Grid.page4096.discount.pull 31 0x7d7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5)
private theorem q304xRead8Ok : q304xRead8.Valid 31 Sample.v :=
  (Grid.verified4096.1.pullFull 31 0x7d7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5)
private def q304xRead9 : Source := (Grid.page0.discount.pull 31 0x0)
private theorem q304xRead9Ok : q304xRead9.Valid 31 Sample.v :=
  (Grid.verified0.1.pullFull 31 0x0)
private def q304xRead10 : Source := (((Grid.aux62976.phi.append 256 Grid.aux69120.phi).append 512 (Grid.aux75264.phi.append 256 Grid.aux81408.phi)).append 1024 (Grid.aux87552.phi.append 256 Grid.aux93696.phi))
private theorem q304xRead10Ok : q304xRead10.Valid 1536 Sample.phi := (((Grid.certified62976.phi.append Grid.certified69120.phi).append (Grid.certified75264.phi.append Grid.certified81408.phi)).append (Grid.certified87552.phi.append Grid.certified93696.phi))
private def q304xRead11 : Source := (q304xRead10.block 31 0x50c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c000c)
private theorem q304xRead11Ok : q304xRead11.Valid 31 Sample.phi := (q304xRead10Ok.block (m:=31) (code:=0x50c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c000c) (by decide +kernel))
private def q304xRead12 : Source := (((Grid.aux62976.dphi.append 256 Grid.aux69120.dphi).append 512 (Grid.aux75264.dphi.append 256 Grid.aux81408.dphi)).append 1024 (Grid.aux87552.dphi.append 256 Grid.aux93696.dphi))
private theorem q304xRead12Ok : q304xRead12.Valid 1536 Sample.dphi := (((Grid.certified62976.dphi.append Grid.certified69120.dphi).append (Grid.certified75264.dphi.append Grid.certified81408.dphi)).append (Grid.certified87552.dphi.append Grid.certified93696.dphi))
private def q304xRead13 : Source := (q304xRead12.block 31 0x50c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c000c)
private theorem q304xRead13Ok : q304xRead13.Valid 31 Sample.dphi := (q304xRead12Ok.block (m:=31) (code:=0x50c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c000c) (by decide +kernel))
private def q304xRead14 : Source := (q304xRead12.block 31 0x50d040d030d020d010d000d050d040d030d020d010d000d050d040d030d020d010d000d050d040d030d020d010d000d050d040d030d020d010d000d000d)
private theorem q304xRead14Ok : q304xRead14.Valid 31 Sample.dphi := (q304xRead12Ok.block (m:=31) (code:=0x50d040d030d020d010d000d050d040d030d020d010d000d050d040d030d020d010d000d050d040d030d020d010d000d050d040d030d020d010d000d000d) (by decide +kernel))
private def q304xRead15 : Source := (((Grid.aux62976.sinc.append 256 Grid.aux69120.sinc).append 512 (Grid.aux75264.sinc.append 256 Grid.aux81408.sinc)).append 1024 (Grid.aux87552.sinc.append 256 Grid.aux93696.sinc))
private theorem q304xRead15Ok : q304xRead15.Valid 1536 Sample.sinc := (((Grid.certified62976.sinc.append Grid.certified69120.sinc).append (Grid.certified75264.sinc.append Grid.certified81408.sinc)).append (Grid.certified87552.sinc.append Grid.certified93696.sinc))
private def q304xRead16 : Source := (q304xRead15.block 31 0x50c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c000c)
private theorem q304xRead16Ok : q304xRead16.Valid 31 Sample.sinc := (q304xRead15Ok.block (m:=31) (code:=0x50c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c000c) (by decide +kernel))
private def q304xRead17 : Source := (q304xRead15.block 31 0x50d040d030d020d010d000d050d040d030d020d010d000d050d040d030d020d010d000d050d040d030d020d010d000d050d040d030d020d010d000d000d)
private theorem q304xRead17Ok : q304xRead17.Valid 31 Sample.sinc := (q304xRead15Ok.block (m:=31) (code:=0x50d040d030d020d010d000d050d040d030d020d010d000d050d040d030d020d010d000d050d040d030d020d010d000d050d040d030d020d010d000d000d) (by decide +kernel))
private def q304xRead18 : Source := (((Grid.aux62976.th.append 256 Grid.aux69120.th).append 512 (Grid.aux75264.th.append 256 Grid.aux81408.th)).append 1024 (Grid.aux87552.th.append 256 Grid.aux93696.th))
private theorem q304xRead18Ok : q304xRead18.Valid 1536 Sample.th := (((Grid.certified62976.th.append Grid.certified69120.th).append (Grid.certified75264.th.append Grid.certified81408.th)).append (Grid.certified87552.th.append Grid.certified93696.th))
private def q304xRead19 : Source := (q304xRead18.block 31 0x50c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c000c)
private theorem q304xRead19Ok : q304xRead19.Valid 31 Sample.th := (q304xRead18Ok.block (m:=31) (code:=0x50c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c050c040c030c020c010c000c000c) (by decide +kernel))
private def q304xRead20 : Source := (q304xRead18.block 31 0x50d040d030d020d010d000d050d040d030d020d010d000d050d040d030d020d010d000d050d040d030d020d010d000d050d040d030d020d010d000d000d)
private theorem q304xRead20Ok : q304xRead20.Valid 31 Sample.th := (q304xRead18Ok.block (m:=31) (code:=0x50d040d030d020d010d000d050d040d030d020d010d000d050d040d030d020d010d000d050d040d030d020d010d000d050d040d030d020d010d000d000d) (by decide +kernel))
def q304xInput : Cubes := ⟨⟨⟨packedWord(31,43,288246868826128384,0x1e00000000030000000000480000000006000000000060000000000000000000078000000000c00000000012000000000180000000001800000000000000000001e00000000030000000000480000000006000000000060000000000000000000078000000000c00000000012000000000180000000001800000000000000000001e00000000030000000000480000000006000000000060000000000000000000000000000000),true⟩,⟨packedWord(31,43,288248518093570048,0x1e00000000030000000000480000000006000000000060000000000000000000078000000000c00000000012000000000180000000001800000000000000000001e00000000030000000000480000000006000000000060000000000000000000078000000000c00000000012000000000180000000001800000000000000000001e00000000030000000000480000000006000000000060000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(31,0,288230469610200104,0x0),true⟩,⟨packedWord(31,0,288230492699944289,0x0),true⟩⟩,⟨⟨packedWord(31,53,288437616913678336,0x5ad01000000002d6808000000016b40400000000b5a02000000005ad01000000002d680800000000afc440000000057e22000000002bf110000000015f88800000000afc440000000057e220000000014819000000000a40c8000000005206400000000290320000000014819000000000a40c80000000023274000000001193a0000000008c9d000000000464e80000000023274000000001193a0000000002edf000000000176f8000000000bb7c0000000005dbe0000000002edf000000000176f8000000000000000000000),true⟩,⟨packedWord(31,54,288643758164017152,0x2d680800000000b5a02000000002d680800000000b5a02000000002d680800000000b5a020000000015f8880000000057e220000000015f8880000000057e220000000015f8880000000057e22000000000a40c80000000029032000000000a40c80000000029032000000000a40c80000000029032000000000464e8000000001193a000000000464e8000000001193a000000000464e8000000001193a000000000176f80000000005dbe000000000176f80000000005dbe000000000176f80000000005dbe0000000000000000000000),true⟩⟩,⟨⟨packedWord(31,0,288230376151711744,0x0),true⟩,⟨packedWord(31,0,288231475663339520,0x0),true⟩⟩⟩
def q304xContract : ContractData := ⟨⟨q304xRead2,q304xRead4⟩,⟨⟨packedWord(31,0,288230424738529280,0x0),true⟩,⟨q304xRead5,q304xRead6⟩⟩,⟨⟨packedWord(31,0,288231609881067520,0x0),true⟩,⟨q304xRead7,q304xRead8⟩⟩,⟨packedWord(31,0,288240748902917111,0x0),packedWord(31,0,288243311582626889,0x0)⟩,⟨q304xRead9,q304xRead7⟩,⟨⟨q304xRead11,⟨q304xRead13,q304xRead14⟩⟩,⟨q304xRead11,⟨q304xRead13,q304xRead14⟩⟩⟩,⟨q304xRead16,q304xRead17⟩,⟨q304xRead19,q304xRead20⟩,⟨⟨packedWord(31,0,288231475663339520,0x0),packedWord(31,0,288231475663339520,0x0)⟩,⟨packedWord(31,0,288235562527314405,0x0),packedWord(31,0,288240134285554408,0x0)⟩,⟨packedWord(31,31,288230380236805528,0x88ad7f4a4bf74ca773dde415a3cd20fb606ab580000000222b5fd292fdd329dcf7790568f3483ed81aad60000000088ad7f4a4bf74ca773dde415a3cd20fb606ab580000000222b5fd292fdd329dcf7790568f3483ed81aad60000000088ad7f4a4bf74ca773dde415a3cd20fb606ab5f6c0d56b),packedWord(31,33,288230376334948413,0xaeb09b4057584da02bac26d015d613680aeb09b4057584da082f94804417ca40220be5201105f2900882f94804417ca4024c59b97c262cdcbe13166e5f098b372f84c59b97c262cdcbe28d8ffa4946c7fd24a363fe9251b1ff4928d8ffa4946c7fd2550c734fd)⟩,⟨packedWord(31,0,288230376151711744,0x0),true⟩,⟨packedWord(31,45,288234225511250113,0x32c6da54b931a8166602bccddf94965de0748c48ce71ebd6adc840c6a0814f2209807f3a220986542c5fd301b1a32469ed132928de4f86c669d536f3f51c53be8ee9a831265005282289c185ea5d9e53038bd99e42c49c5869a717b7589099e8cc1ab6ed8ae23a6cc1a42a13680fe190f0a94da5ae6645c85547fb1e32b55f99bca1be56ea83218236253a7478162a7c745fa0d918f0c6ea082d225ca2d84dfff8a83b42e31cc0e85400000000000),true⟩⟩⟩
theorem q304xContractValid : q304xContract.Valid 31 := ⟨⟨q304xRead2Ok,q304xRead4Ok⟩,⟨q304xRead5Ok,q304xRead6Ok⟩,⟨q304xRead7Ok,q304xRead8Ok⟩,⟨q304xRead9Ok,q304xRead7Ok⟩,⟨⟨q304xRead11Ok,⟨q304xRead13Ok,q304xRead14Ok⟩⟩,⟨q304xRead11Ok,⟨q304xRead13Ok,q304xRead14Ok⟩⟩⟩,⟨q304xRead16Ok,q304xRead17Ok⟩,⟨q304xRead19Ok,q304xRead20Ok⟩⟩
theorem q304xCheck : Wide.empty q304xContract 31 .long q304xInput = true := by decide +kernel
theorem q304xDone  : Solved pMidEight .long 1 31 q304xInput := Wide.empty_correct q304xContractValid q304xCheck
end FreeOrder.FullInfo.Packed.GenEightLong
