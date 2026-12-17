import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile65536
import FreeOrder.FullInfo.HighGrid.Tile71680
import FreeOrder.FullInfo.HighGrid.Tile77824
import FreeOrder.FullInfo.HighGrid.Tile83968
import FreeOrder.FullInfo.HighGrid.Tile90112
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page33
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.PriceGrid.Page39
import FreeOrder.FullInfo.PriceGrid.Page42
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.MiddleTwo
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenTwoLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q196xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q196xRead1Ok : q196xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q196xRead2 : Source := (q196xRead1.block 12 0x80006000400020000000800060004000200000002000000)
private theorem q196xRead2Ok : q196xRead2.Valid 12 Sample.v := (q196xRead1Ok.block (m:=12) (code:=0x80006000400020000000800060004000200000002000000) (by decide +kernel))
private def q196xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q196xRead3Ok : q196xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q196xRead4 : Source := (q196xRead3.block 12 0x80006000400020000000800060004000200000002000000)
private theorem q196xRead4Ok : q196xRead4.Valid 12 Sample.v := (q196xRead3Ok.block (m:=12) (code:=0x80006000400020000000800060004000200000002000000) (by decide +kernel))
private def q196xRead5 : Source := (Grid.page0.discount.pull 12 0xc06030180c06030180c0603018)
private theorem q196xRead5Ok : q196xRead5.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0xc06030180c06030180c0603018)
private def q196xRead6 : Source := (Grid.page0.discount.pull 12 0xc86432190c86432190c8643219)
private theorem q196xRead6Ok : q196xRead6.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0xc86432190c86432190c8643219)
private def q196xRead7 : Source := (Grid.page7680.discount.pull 12 0xa5d2e974ba5d2e974ba5d2e974b)
private theorem q196xRead7Ok : q196xRead7.Valid 12 Sample.v :=
  (Grid.verified7680.1.pullFull 12 0xa5d2e974ba5d2e974ba5d2e974b)
private def q196xRead8 : Source := (Grid.page7680.discount.pull 12 0xa6532994ca6532994ca6532994c)
private theorem q196xRead8Ok : q196xRead8.Valid 12 Sample.v :=
  (Grid.verified7680.1.pullFull 12 0xa6532994ca6532994ca6532994c)
private def q196xRead9 : Source := (Grid.page1536.discount.pull 12 0xa5d2e974ba5d2e974ba5d2e974b)
private theorem q196xRead9Ok : q196xRead9.Valid 12 Sample.v :=
  (Grid.verified1536.1.pullFull 12 0xa5d2e974ba5d2e974ba5d2e974b)
private def q196xRead10 : Source := (((Grid.aux65536.phi.append 256 Grid.aux71680.phi).append 512 (Grid.aux77824.phi.append 256 Grid.aux83968.phi)).append 1024 Grid.aux90112.phi)
private theorem q196xRead10Ok : q196xRead10.Valid 1280 Sample.phi := (((Grid.certified65536.phi.append Grid.certified71680.phi).append (Grid.certified77824.phi.append Grid.certified83968.phi)).append Grid.certified90112.phi)
private def q196xRead11 : Source := (q196xRead10.block 12 0x4b503b502b501b500b504b503b502b501b500b501b500b5)
private theorem q196xRead11Ok : q196xRead11.Valid 12 Sample.phi := (q196xRead10Ok.block (m:=12) (code:=0x4b503b502b501b500b504b503b502b501b500b501b500b5) (by decide +kernel))
private def q196xRead12 : Source := (((Grid.aux65536.dphi.append 256 Grid.aux71680.dphi).append 512 (Grid.aux77824.dphi.append 256 Grid.aux83968.dphi)).append 1024 Grid.aux90112.dphi)
private theorem q196xRead12Ok : q196xRead12.Valid 1280 Sample.dphi := (((Grid.certified65536.dphi.append Grid.certified71680.dphi).append (Grid.certified77824.dphi.append Grid.certified83968.dphi)).append Grid.certified90112.dphi)
private def q196xRead13 : Source := (q196xRead12.block 12 0x4b503b502b501b500b504b503b502b501b500b501b500b5)
private theorem q196xRead13Ok : q196xRead13.Valid 12 Sample.dphi := (q196xRead12Ok.block (m:=12) (code:=0x4b503b502b501b500b504b503b502b501b500b501b500b5) (by decide +kernel))
private def q196xRead14 : Source := (q196xRead12.block 12 0x4b603b602b601b600b604b603b602b601b600b601b600b6)
private theorem q196xRead14Ok : q196xRead14.Valid 12 Sample.dphi := (q196xRead12Ok.block (m:=12) (code:=0x4b603b602b601b600b604b603b602b601b600b601b600b6) (by decide +kernel))
private def q196xRead15 : Source := (((Grid.aux65536.sinc.append 256 Grid.aux71680.sinc).append 512 (Grid.aux77824.sinc.append 256 Grid.aux83968.sinc)).append 1024 Grid.aux90112.sinc)
private theorem q196xRead15Ok : q196xRead15.Valid 1280 Sample.sinc := (((Grid.certified65536.sinc.append Grid.certified71680.sinc).append (Grid.certified77824.sinc.append Grid.certified83968.sinc)).append Grid.certified90112.sinc)
private def q196xRead16 : Source := (q196xRead15.block 12 0x4b503b502b501b500b504b503b502b501b500b501b500b5)
private theorem q196xRead16Ok : q196xRead16.Valid 12 Sample.sinc := (q196xRead15Ok.block (m:=12) (code:=0x4b503b502b501b500b504b503b502b501b500b501b500b5) (by decide +kernel))
private def q196xRead17 : Source := (q196xRead15.block 12 0x4b603b602b601b600b604b603b602b601b600b601b600b6)
private theorem q196xRead17Ok : q196xRead17.Valid 12 Sample.sinc := (q196xRead15Ok.block (m:=12) (code:=0x4b603b602b601b600b604b603b602b601b600b601b600b6) (by decide +kernel))
private def q196xRead18 : Source := (((Grid.aux65536.th.append 256 Grid.aux71680.th).append 512 (Grid.aux77824.th.append 256 Grid.aux83968.th)).append 1024 Grid.aux90112.th)
private theorem q196xRead18Ok : q196xRead18.Valid 1280 Sample.th := (((Grid.certified65536.th.append Grid.certified71680.th).append (Grid.certified77824.th.append Grid.certified83968.th)).append Grid.certified90112.th)
private def q196xRead19 : Source := (q196xRead18.block 12 0x4b503b502b501b500b504b503b502b501b500b501b500b5)
private theorem q196xRead19Ok : q196xRead19.Valid 12 Sample.th := (q196xRead18Ok.block (m:=12) (code:=0x4b503b502b501b500b504b503b502b501b500b501b500b5) (by decide +kernel))
private def q196xRead20 : Source := (q196xRead18.block 12 0x4b603b602b601b600b604b603b602b601b600b601b600b6)
private theorem q196xRead20Ok : q196xRead20.Valid 12 Sample.th := (q196xRead18Ok.block (m:=12) (code:=0x4b603b602b601b600b604b603b602b601b600b601b600b6) (by decide +kernel))
def q196xInput : Cubes := ⟨⟨⟨packedWord(12,43,288248518093570048,0xc00000000012000000000180000000001800000000000000000001800000000024000000000300000000003000000000000000000000c00000000000000000000),true⟩,⟨packedWord(12,43,288250167361011712,0xc00000000012000000000180000000001800000000000000000001800000000024000000000300000000003000000000000000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(12,0,288230389345851277,0x0),true⟩,⟨packedWord(12,0,288230398141944300,0x0),true⟩⟩,⟨⟨packedWord(12,53,289880605666050048,0x8c9d000000000464e80000000023274000000001193a0000000008c9d000000000176f8000000000bb7c0000000005dbe0000000002edf000000000176f800000000000000000000000000000000000),true⟩,⟨packedWord(12,54,291529735668760576,0x8c9d000000000232740000000008c9d000000000232740000000008c9d0000000000bb7c0000000002edf0000000000bb7c0000000002edf0000000000bb7c000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(12,0,288230376151711744,0x0),true⟩,⟨packedWord(12,0,288231475663339520,0x0),true⟩⟩⟩
def q196xContract : ContractData := ⟨⟨q196xRead2,q196xRead4⟩,⟨⟨packedWord(12,0,288230382594162688,0x0),true⟩,⟨q196xRead5,q196xRead6⟩⟩,⟨⟨packedWord(12,0,288232526588149760,0x0),true⟩,⟨q196xRead7,q196xRead8⟩⟩,⟨packedWord(12,0,288285351733099344,0x0),packedWord(12,0,288322002120695245,0x0)⟩,⟨q196xRead9,q196xRead7⟩,⟨⟨q196xRead11,⟨q196xRead13,q196xRead14⟩⟩,⟨q196xRead11,⟨q196xRead13,q196xRead14⟩⟩⟩,⟨q196xRead16,q196xRead17⟩,⟨q196xRead19,q196xRead20⟩,⟨⟨packedWord(12,0,288231498111556290,0x0),packedWord(12,0,288232214407148975,0x0)⟩,⟨packedWord(12,0,288264022298809474,0x0),packedWord(12,0,288310647724618221,0x0)⟩,⟨packedWord(12,28,288230376750243142,0x29ad22b59eaf679268921d576430000000029ad22b59eaf679268921d5764309268921d576430),packedWord(12,30,288230376334948413,0xaeb09b42bac26d0aeb09b42bac26d0aeb09b482f948060be5201)⟩,⟨packedWord(12,0,288230376151711744,0x0),true⟩,⟨packedWord(12,44,288240545788066271,0x73fd596eab67d74f1eb351880583df40993e9e9f5a11a16fd62d3d526b022a27032d6204dd75534da9925b783d437e1c92b46d3a547d830000000000006c364ddf83),true⟩⟩⟩
theorem q196xContractValid : q196xContract.Valid 12 := ⟨⟨q196xRead2Ok,q196xRead4Ok⟩,⟨q196xRead5Ok,q196xRead6Ok⟩,⟨q196xRead7Ok,q196xRead8Ok⟩,⟨q196xRead9Ok,q196xRead7Ok⟩,⟨⟨q196xRead11Ok,⟨q196xRead13Ok,q196xRead14Ok⟩⟩,⟨q196xRead11Ok,⟨q196xRead13Ok,q196xRead14Ok⟩⟩⟩,⟨q196xRead16Ok,q196xRead17Ok⟩,⟨q196xRead19Ok,q196xRead20Ok⟩⟩
theorem q196xCheck : Wide.empty q196xContract 12 .long q196xInput = true := by decide +kernel
theorem q196xDone  : Solved pMiddleTwo .long 1 12 q196xInput := Wide.empty_correct q196xContractValid q196xCheck
end FreeOrder.FullInfo.Packed.GenTwoLong
