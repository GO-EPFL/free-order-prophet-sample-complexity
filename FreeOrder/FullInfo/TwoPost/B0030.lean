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
namespace FreeOrder.FullInfo.Packed.GenTwoPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q30xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q30xRead1Ok : q30xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q30xRead2 : Source := (q30xRead1.block 12 0x80006000400020000000800060004000200000002000000)
private theorem q30xRead2Ok : q30xRead2.Valid 12 Sample.v := (q30xRead1Ok.block (m:=12) (code:=0x80006000400020000000800060004000200000002000000) (by decide +kernel))
private def q30xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q30xRead3Ok : q30xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q30xRead4 : Source := (q30xRead3.block 12 0x80006000400020000000800060004000200000002000000)
private theorem q30xRead4Ok : q30xRead4.Valid 12 Sample.v := (q30xRead3Ok.block (m:=12) (code:=0x80006000400020000000800060004000200000002000000) (by decide +kernel))
private def q30xRead5 : Source := (Grid.page0.discount.pull 12 0xc06030180c06030180c0603018)
private theorem q30xRead5Ok : q30xRead5.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0xc06030180c06030180c0603018)
private def q30xRead6 : Source := (Grid.page0.discount.pull 12 0xc86432190c86432190c8643219)
private theorem q30xRead6Ok : q30xRead6.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0xc86432190c86432190c8643219)
private def q30xRead7 : Source := (Grid.page7680.discount.pull 12 0xa5d2e974ba5d2e974ba5d2e974b)
private theorem q30xRead7Ok : q30xRead7.Valid 12 Sample.v :=
  (Grid.verified7680.1.pullFull 12 0xa5d2e974ba5d2e974ba5d2e974b)
private def q30xRead8 : Source := (Grid.page7680.discount.pull 12 0xa6532994ca6532994ca6532994c)
private theorem q30xRead8Ok : q30xRead8.Valid 12 Sample.v :=
  (Grid.verified7680.1.pullFull 12 0xa6532994ca6532994ca6532994c)
private def q30xRead9 : Source := (Grid.page1536.discount.pull 12 0xa5d2e974ba5d2e974ba5d2e974b)
private theorem q30xRead9Ok : q30xRead9.Valid 12 Sample.v :=
  (Grid.verified1536.1.pullFull 12 0xa5d2e974ba5d2e974ba5d2e974b)
private def q30xRead10 : Source := (((Grid.aux65536.phi.append 256 Grid.aux71680.phi).append 512 (Grid.aux77824.phi.append 256 Grid.aux83968.phi)).append 1024 Grid.aux90112.phi)
private theorem q30xRead10Ok : q30xRead10.Valid 1280 Sample.phi := (((Grid.certified65536.phi.append Grid.certified71680.phi).append (Grid.certified77824.phi.append Grid.certified83968.phi)).append Grid.certified90112.phi)
private def q30xRead11 : Source := (q30xRead10.block 12 0x4b503b502b501b500b504b503b502b501b500b501b500b5)
private theorem q30xRead11Ok : q30xRead11.Valid 12 Sample.phi := (q30xRead10Ok.block (m:=12) (code:=0x4b503b502b501b500b504b503b502b501b500b501b500b5) (by decide +kernel))
private def q30xRead12 : Source := (((Grid.aux65536.dphi.append 256 Grid.aux71680.dphi).append 512 (Grid.aux77824.dphi.append 256 Grid.aux83968.dphi)).append 1024 Grid.aux90112.dphi)
private theorem q30xRead12Ok : q30xRead12.Valid 1280 Sample.dphi := (((Grid.certified65536.dphi.append Grid.certified71680.dphi).append (Grid.certified77824.dphi.append Grid.certified83968.dphi)).append Grid.certified90112.dphi)
private def q30xRead13 : Source := (q30xRead12.block 12 0x4b503b502b501b500b504b503b502b501b500b501b500b5)
private theorem q30xRead13Ok : q30xRead13.Valid 12 Sample.dphi := (q30xRead12Ok.block (m:=12) (code:=0x4b503b502b501b500b504b503b502b501b500b501b500b5) (by decide +kernel))
private def q30xRead14 : Source := (q30xRead12.block 12 0x4b603b602b601b600b604b603b602b601b600b601b600b6)
private theorem q30xRead14Ok : q30xRead14.Valid 12 Sample.dphi := (q30xRead12Ok.block (m:=12) (code:=0x4b603b602b601b600b604b603b602b601b600b601b600b6) (by decide +kernel))
private def q30xRead15 : Source := (((Grid.aux65536.sinc.append 256 Grid.aux71680.sinc).append 512 (Grid.aux77824.sinc.append 256 Grid.aux83968.sinc)).append 1024 Grid.aux90112.sinc)
private theorem q30xRead15Ok : q30xRead15.Valid 1280 Sample.sinc := (((Grid.certified65536.sinc.append Grid.certified71680.sinc).append (Grid.certified77824.sinc.append Grid.certified83968.sinc)).append Grid.certified90112.sinc)
private def q30xRead16 : Source := (q30xRead15.block 12 0x4b503b502b501b500b504b503b502b501b500b501b500b5)
private theorem q30xRead16Ok : q30xRead16.Valid 12 Sample.sinc := (q30xRead15Ok.block (m:=12) (code:=0x4b503b502b501b500b504b503b502b501b500b501b500b5) (by decide +kernel))
private def q30xRead17 : Source := (q30xRead15.block 12 0x4b603b602b601b600b604b603b602b601b600b601b600b6)
private theorem q30xRead17Ok : q30xRead17.Valid 12 Sample.sinc := (q30xRead15Ok.block (m:=12) (code:=0x4b603b602b601b600b604b603b602b601b600b601b600b6) (by decide +kernel))
private def q30xRead18 : Source := (((Grid.aux65536.th.append 256 Grid.aux71680.th).append 512 (Grid.aux77824.th.append 256 Grid.aux83968.th)).append 1024 Grid.aux90112.th)
private theorem q30xRead18Ok : q30xRead18.Valid 1280 Sample.th := (((Grid.certified65536.th.append Grid.certified71680.th).append (Grid.certified77824.th.append Grid.certified83968.th)).append Grid.certified90112.th)
private def q30xRead19 : Source := (q30xRead18.block 12 0x4b503b502b501b500b504b503b502b501b500b501b500b5)
private theorem q30xRead19Ok : q30xRead19.Valid 12 Sample.th := (q30xRead18Ok.block (m:=12) (code:=0x4b503b502b501b500b504b503b502b501b500b501b500b5) (by decide +kernel))
private def q30xRead20 : Source := (q30xRead18.block 12 0x4b603b602b601b600b604b603b602b601b600b601b600b6)
private theorem q30xRead20Ok : q30xRead20.Valid 12 Sample.th := (q30xRead18Ok.block (m:=12) (code:=0x4b603b602b601b600b604b603b602b601b600b601b600b6) (by decide +kernel))
def q30xInput : Cubes := ⟨⟨⟨packedWord(12,43,288248518093570048,0xc00000000012000000000180000000001800000000000000000001800000000024000000000300000000003000000000000000000000c00000000000000000000),true⟩,⟨packedWord(12,43,288250167361011712,0xc00000000012000000000180000000001800000000000000000001800000000024000000000300000000003000000000000000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(12,0,288230389345851277,0x0),true⟩,⟨packedWord(12,0,288230398141944300,0x0),true⟩⟩,⟨⟨packedWord(12,53,289880605666050048,0x8c9d000000000464e80000000023274000000001193a0000000008c9d000000000176f8000000000bb7c0000000005dbe0000000002edf000000000176f800000000000000000000000000000000000),true⟩,⟨packedWord(12,54,291529735668760576,0x8c9d000000000232740000000008c9d000000000232740000000008c9d0000000000bb7c0000000002edf0000000000bb7c0000000002edf0000000000bb7c000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(12,0,288231475663339520,0x0),true⟩,⟨packedWord(12,0,288256764430778368,0x0),true⟩⟩⟩
def q30xContract : ContractData := ⟨⟨q30xRead2,q30xRead4⟩,⟨⟨packedWord(12,0,288230382594162688,0x0),true⟩,⟨q30xRead5,q30xRead6⟩⟩,⟨⟨packedWord(12,0,288232526588149760,0x0),true⟩,⟨q30xRead7,q30xRead8⟩⟩,⟨packedWord(12,0,288285351733099344,0x0),packedWord(12,0,288322002120695245,0x0)⟩,⟨q30xRead9,q30xRead7⟩,⟨⟨q30xRead11,⟨q30xRead13,q30xRead14⟩⟩,⟨q30xRead11,⟨q30xRead13,q30xRead14⟩⟩⟩,⟨q30xRead16,q30xRead17⟩,⟨q30xRead19,q30xRead20⟩,⟨⟨packedWord(12,0,288231498111556290,0x0),packedWord(12,0,288232214407148975,0x0)⟩,⟨packedWord(12,0,288264022298809474,0x0),packedWord(12,0,288310647724618221,0x0)⟩,⟨packedWord(12,28,288230376750243142,0x29ad22b59eaf679268921d576430000000029ad22b59eaf679268921d5764309268921d576430),packedWord(12,30,288230376334948413,0xaeb09b42bac26d0aeb09b42bac26d0aeb09b482f948060be5201)⟩,⟨packedWord(12,0,288230376151711744,0x0),true⟩,⟨packedWord(12,44,288240545788066271,0x73fd596eab67d74f1eb351880583df40993e9e9f5a11a16fd62d3d526b022a27032d6204dd75534da9925b783d437e1c92b46d3a547d830000000000006c364ddf83),true⟩⟩⟩
theorem q30xContractValid : q30xContract.Valid 12 := ⟨⟨q30xRead2Ok,q30xRead4Ok⟩,⟨q30xRead5Ok,q30xRead6Ok⟩,⟨q30xRead7Ok,q30xRead8Ok⟩,⟨q30xRead9Ok,q30xRead7Ok⟩,⟨⟨q30xRead11Ok,⟨q30xRead13Ok,q30xRead14Ok⟩⟩,⟨q30xRead11Ok,⟨q30xRead13Ok,q30xRead14Ok⟩⟩⟩,⟨q30xRead16Ok,q30xRead17Ok⟩,⟨q30xRead19Ok,q30xRead20Ok⟩⟩
theorem q30xCheck : Wide.empty q30xContract 12 .post q30xInput = true := by decide +kernel
theorem q30xDone  : Solved pMiddleTwo .post 1 12 q30xInput := Wide.empty_correct q30xContractValid q30xCheck
end FreeOrder.FullInfo.Packed.GenTwoPost
