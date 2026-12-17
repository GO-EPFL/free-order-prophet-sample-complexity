import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page06
import FreeOrder.FullInfo.AuxGrid.Page08
import FreeOrder.FullInfo.AuxGrid.Page13
import FreeOrder.FullInfo.AuxGrid.Page19
import FreeOrder.FullInfo.AuxGrid.Page25
import FreeOrder.FullInfo.AuxGrid.Page31
import FreeOrder.FullInfo.AuxGrid.Page37
import FreeOrder.FullInfo.AuxGrid.Page43
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page15
import FreeOrder.FullInfo.PriceGrid.Page18
import FreeOrder.FullInfo.PriceGrid.Page21
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.PriceGrid.Page27
import FreeOrder.FullInfo.MiddleZero
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenZeroLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q94xRead1 : Source := ((((Grid.page0.discount.append 512 Grid.page6144.discount).append 1024 (Grid.page12288.discount.append 512 Grid.page18432.discount)).append 2048 ((Grid.page24576.discount.append 512 Grid.page49152.discount).append 1024 (Grid.page30720.discount.append 512 Grid.page36864.discount))).append 4096 Grid.page43008.discount)
private theorem q94xRead1Ok : q94xRead1.Valid 4608 Sample.v := ((((Grid.verified0.1.append Grid.verified6144.1).append (Grid.verified12288.1.append Grid.verified18432.1)).append ((Grid.verified24576.1.append Grid.verified49152.1).append (Grid.verified30720.1.append Grid.verified36864.1))).append Grid.verified43008.1)
private def q94xRead2 : Source := (q94xRead1.block 19 0x10000e000c00080006000400020000000a000a00080006000400020000000400020000000000)
private theorem q94xRead2Ok : q94xRead2.Valid 19 Sample.v := (q94xRead1Ok.block (m:=19) (code:=0x10000e000c00080006000400020000000a000a00080006000400020000000400020000000000) (by decide +kernel))
private def q94xRead3 : Source := ((((Grid.page6144.discount.append 512 Grid.page12288.discount).append 1024 (Grid.page18432.discount.append 512 Grid.page24576.discount)).append 2048 ((Grid.page30720.discount.append 512 Grid.page55296.discount).append 1024 (Grid.page36864.discount.append 512 Grid.page43008.discount))).append 4096 Grid.page49152.discount)
private theorem q94xRead3Ok : q94xRead3.Valid 4608 Sample.v := ((((Grid.verified6144.1.append Grid.verified12288.1).append (Grid.verified18432.1.append Grid.verified24576.1)).append ((Grid.verified30720.1.append Grid.verified55296.1).append (Grid.verified36864.1.append Grid.verified43008.1))).append Grid.verified49152.1)
private def q94xRead4 : Source := (q94xRead3.block 19 0x10000e000c00080006000400020000000a000a00080006000400020000000400020000000000)
private theorem q94xRead4Ok : q94xRead4.Valid 19 Sample.v := (q94xRead3Ok.block (m:=19) (code:=0x10000e000c00080006000400020000000a000a00080006000400020000000400020000000000) (by decide +kernel))
private def q94xRead5 : Source := (Grid.page0.discount.pull 19 0x1008040200c0000000100804018000000000000000)
private theorem q94xRead5Ok : q94xRead5.Valid 19 Sample.v :=
  (Grid.verified0.1.pullFull 19 0x1008040200c0000000100804018000000000000000)
private def q94xRead6 : Source := (Grid.page0.discount.pull 19 0x140a05028100201008140a05020040201008040201)
private theorem q94xRead6Ok : q94xRead6.Valid 19 Sample.v :=
  (Grid.verified0.1.pullFull 19 0x140a05028100201008140a05020040201008040201)
private def q94xRead7 : Source := ((Grid.page0.discount.append 512 Grid.page5632.discount).append 1024 (Grid.page9728.discount.append 512 Grid.page10240.discount))
private theorem q94xRead7Ok : q94xRead7.Valid 2048 Sample.v := ((Grid.verified0.1.append Grid.verified5632.1).append (Grid.verified9728.1.append Grid.verified10240.1))
private def q94xRead8 : Source := (q94xRead7.block 19 0x6ed06ed06ed06eb06c304290316000006ed06ed06eb06c30429031600000429031600000000)
private theorem q94xRead8Ok : q94xRead8.Valid 19 Sample.v := (q94xRead7Ok.block (m:=19) (code:=0x6ed06ed06ed06eb06c304290316000006ed06ed06eb06c30429031600000429031600000000) (by decide +kernel))
private def q94xRead9 : Source := (q94xRead7.block 19 0x6ee06ee06ee06ec06c4042a0317000106ee06ee06ec06c4042a03170001042a031700010001)
private theorem q94xRead9Ok : q94xRead9.Valid 19 Sample.v := (q94xRead7Ok.block (m:=19) (code:=0x6ee06ee06ee06ec06c4042a0317000106ee06ee06ec06c4042a03170001042a031700010001) (by decide +kernel))
private def q94xRead10 : Source := ((Grid.page0.discount.append 512 Grid.page3584.discount).append 1024 Grid.page4096.discount)
private theorem q94xRead10Ok : q94xRead10.Valid 1536 Sample.v := ((Grid.verified0.1.append Grid.verified3584.1).append Grid.verified4096.1)
private def q94xRead11 : Source := (q94xRead10.block 19 0x4ed04ed04ed04eb04c302290000000004ed04ed04eb04c30229000000000229000000000000)
private theorem q94xRead11Ok : q94xRead11.Valid 19 Sample.v := (q94xRead10Ok.block (m:=19) (code:=0x4ed04ed04ed04eb04c302290000000004ed04ed04eb04c30229000000000229000000000000) (by decide +kernel))
private def q94xRead12 : Source := (((Grid.aux6144.phi.append 256 Grid.aux8448.phi).append 512 (Grid.aux14080.phi.append 256 Grid.aux20224.phi)).append 1024 ((Grid.aux44800.phi.append 256 Grid.aux26368.phi).append 512 (Grid.aux32512.phi.append 256 Grid.aux38656.phi)))
private theorem q94xRead12Ok : q94xRead12.Valid 2048 Sample.phi := (((Grid.certified6144.phi.append Grid.certified8448.phi).append (Grid.certified14080.phi.append Grid.certified20224.phi)).append ((Grid.certified44800.phi.append Grid.certified26368.phi).append (Grid.certified32512.phi.append Grid.certified38656.phi)))
private def q94xRead13 : Source := (q94xRead12.block 19 0x713061305130315023d01d700ea0000041304130315023d01d700ea000001d700ea00000000)
private theorem q94xRead13Ok : q94xRead13.Valid 19 Sample.phi := (q94xRead12Ok.block (m:=19) (code:=0x713061305130315023d01d700ea0000041304130315023d01d700ea000001d700ea00000000) (by decide +kernel))
private def q94xRead14 : Source := (((Grid.aux6144.dphi.append 256 Grid.aux8448.dphi).append 512 (Grid.aux14080.dphi.append 256 Grid.aux20224.dphi)).append 1024 ((Grid.aux44800.dphi.append 256 Grid.aux26368.dphi).append 512 (Grid.aux32512.dphi.append 256 Grid.aux38656.dphi)))
private theorem q94xRead14Ok : q94xRead14.Valid 2048 Sample.dphi := (((Grid.certified6144.dphi.append Grid.certified8448.dphi).append (Grid.certified14080.dphi.append Grid.certified20224.dphi)).append ((Grid.certified44800.dphi.append Grid.certified26368.dphi).append (Grid.certified32512.dphi.append Grid.certified38656.dphi)))
private def q94xRead15 : Source := (q94xRead14.block 19 0x713061305130315023d01d700ea0000041304130315023d01d700ea000001d700ea00000000)
private theorem q94xRead15Ok : q94xRead15.Valid 19 Sample.dphi := (q94xRead14Ok.block (m:=19) (code:=0x713061305130315023d01d700ea0000041304130315023d01d700ea000001d700ea00000000) (by decide +kernel))
private def q94xRead16 : Source := (q94xRead14.block 19 0x714061405140316023e01d800eb0001041404140316023e01d800eb000101d800eb00010001)
private theorem q94xRead16Ok : q94xRead16.Valid 19 Sample.dphi := (q94xRead14Ok.block (m:=19) (code:=0x714061405140316023e01d800eb0001041404140316023e01d800eb000101d800eb00010001) (by decide +kernel))
private def q94xRead17 : Source := (((Grid.aux6144.sinc.append 256 Grid.aux8448.sinc).append 512 (Grid.aux14080.sinc.append 256 Grid.aux20224.sinc)).append 1024 ((Grid.aux44800.sinc.append 256 Grid.aux26368.sinc).append 512 (Grid.aux32512.sinc.append 256 Grid.aux38656.sinc)))
private theorem q94xRead17Ok : q94xRead17.Valid 2048 Sample.sinc := (((Grid.certified6144.sinc.append Grid.certified8448.sinc).append (Grid.certified14080.sinc.append Grid.certified20224.sinc)).append ((Grid.certified44800.sinc.append Grid.certified26368.sinc).append (Grid.certified32512.sinc.append Grid.certified38656.sinc)))
private def q94xRead18 : Source := (q94xRead17.block 19 0x713061305130315023d01d700ea0000041304130315023d01d700ea000001d700ea00000000)
private theorem q94xRead18Ok : q94xRead18.Valid 19 Sample.sinc := (q94xRead17Ok.block (m:=19) (code:=0x713061305130315023d01d700ea0000041304130315023d01d700ea000001d700ea00000000) (by decide +kernel))
private def q94xRead19 : Source := (q94xRead17.block 19 0x714061405140316023e01d800eb0001041404140316023e01d800eb000101d800eb00010001)
private theorem q94xRead19Ok : q94xRead19.Valid 19 Sample.sinc := (q94xRead17Ok.block (m:=19) (code:=0x714061405140316023e01d800eb0001041404140316023e01d800eb000101d800eb00010001) (by decide +kernel))
private def q94xRead20 : Source := (((Grid.aux6144.th.append 256 Grid.aux8448.th).append 512 (Grid.aux14080.th.append 256 Grid.aux20224.th)).append 1024 ((Grid.aux44800.th.append 256 Grid.aux26368.th).append 512 (Grid.aux32512.th.append 256 Grid.aux38656.th)))
private theorem q94xRead20Ok : q94xRead20.Valid 2048 Sample.th := (((Grid.certified6144.th.append Grid.certified8448.th).append (Grid.certified14080.th.append Grid.certified20224.th)).append ((Grid.certified44800.th.append Grid.certified26368.th).append (Grid.certified32512.th.append Grid.certified38656.th)))
private def q94xRead21 : Source := (q94xRead20.block 19 0x713061305130315023d01d700ea0000041304130315023d01d700ea000001d700ea00000000)
private theorem q94xRead21Ok : q94xRead21.Valid 19 Sample.th := (q94xRead20Ok.block (m:=19) (code:=0x713061305130315023d01d700ea0000041304130315023d01d700ea000001d700ea00000000) (by decide +kernel))
private def q94xRead22 : Source := (q94xRead20.block 19 0x714061405140316023e01d800eb0001041404140316023e01d800eb000101d800eb00010001)
private theorem q94xRead22Ok : q94xRead22.Valid 19 Sample.th := (q94xRead20Ok.block (m:=19) (code:=0x714061405140316023e01d800eb0001041404140316023e01d800eb000101d800eb00010001) (by decide +kernel))
def q94xInput : Cubes := ⟨⟨⟨packedWord(19,44,288230376151711744,0xa800000000090000000000780000000006000000000048000000000300000000001800000000000000000000c0000000000c0000000000600000000004800000000030000000000180000000000000000000030000000000180000000000000000000000000000000),true⟩,⟨packedWord(19,44,288232025419153408,0xa800000000090000000000780000000006000000000048000000000300000000001800000000000000000000c0000000000c0000000000600000000004800000000030000000000180000000000000000000030000000000180000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(19,0,288230378350734999,0x0),true⟩,⟨packedWord(19,0,288230382748781511,0x0),true⟩⟩,⟨⟨packedWord(19,53,289056040664694784,0x5206400000000290320000000014819000000000a40c8000000005206400000000290320000000014819000000000a40c8000000005206400000000290320000000008c9d000000000464e80000000023274000000001193a0000000008c9d000000000176f8000000000bb7c0000000005dbe0000000000000000000000),true⟩,⟨packedWord(19,54,289880605666050048,0x29032000000000a40c80000000029032000000000a40c80000000029032000000000a40c80000000029032000000000a40c80000000029032000000000a40c8000000001193a000000000464e8000000001193a000000000464e8000000001193a000000000176f80000000005dbe000000000176f80000000000000000000000),true⟩⟩,⟨⟨packedWord(19,40,288230376151711744,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(19,40,288230925907525632,0x8000000000800000000080000000008000000000800000000080000000008000000000800000000080000000000000000000800000000080000000008000000000800000000080000000008000000000800000000080000000008000000000),true⟩⟩⟩
def q94xContract : ContractData := ⟨⟨q94xRead2,q94xRead4⟩,⟨⟨packedWord(19,31,288230376151711744,0x10000000200000004000000080000000c0000000000000000000000000000010000000200000004000000060000000000000000000000000000000000000000000000000000000000000),true⟩,⟨q94xRead5,q94xRead6⟩⟩,⟨⟨packedWord(19,42,288230376151711744,0x28ed0000000a3b400000028ed0000000a3ac00000028c3000000098a400000017160000000000000000028ed0000000a3b400000028eb0000000a30c000000262900000005c580000000000000000098a400000017160000000000000000000000000000),true⟩,⟨q94xRead8,q94xRead9⟩⟩,⟨packedWord(19,0,288413628089664855,0x0),packedWord(19,0,288780131965737745,0x0)⟩,⟨q94xRead11,q94xRead8⟩,⟨⟨q94xRead13,⟨q94xRead15,q94xRead16⟩⟩,⟨q94xRead13,⟨q94xRead15,q94xRead16⟩⟩⟩,⟨q94xRead18,q94xRead19⟩,⟨q94xRead21,q94xRead22⟩,⟨⟨packedWord(19,34,288231475663339520,0x18bb2c07d62ecb01f58bb2c07d630594ab593f28d768c20ce4b4000000000000000018bb2c07d62ecb01f58c1652ad64fca35da3083392d000000000000000008c20ce4b40000000000000000000000000),packedWord(19,38,288231475663339520,0x2316f9b8eb8c5be6e3ae316f9b8eb8c83d3834e3eb3690fcd239a414600000000000000000002316f9b8eb8c5be6e3ae320f4e0d38facda43f348e6905180000000000000000000d239a414600000000000000000000000000000)⟩,⟨packedWord(19,46,288322002120681355,0x28615973e296a18565cf8a5a8615973e296a1757444be8680d72b983ce8a92a6de432c000000000000000000000028615973e296a18565cf8a5a85d5d112fa1a035cae60f3a2a4a9b790cb000000000000000000000008a92a6de432c0000000000000000000000000000000000),packedWord(19,48,288505254058724745,0xd60cc8b53d45d60cc8b53d45d60cc8b53d45d6089cc9dc3dd5b4d098a978cfd6a9dd7b5d9a730dfe9c76000000000000d60cc8b53d45d60cc8b53d45d6089cc9dc3dd5b4d098a978cfd6a9dd7b5d9a730dfe9c76000000000000cfd6a9dd7b5d9a730dfe9c76000000000000000000000000)⟩,⟨packedWord(19,31,288230376352680066,0x79ca05424329f4085e0d741d1480ee67f298658ff4285483260ab96ce2d1a0000000000000000e8a407733f94c32c7fa142a4193055cb67168d63fd0a1520c982ae5b38b46cb67168d),packedWord(19,31,288230376334948413,0xaeb09b415d613682bac26d057584da0aeb09b4417ca40282f9480505f2900cc59b97c)⟩,⟨packedWord(19,0,288230376151711744,0x0),true⟩,⟨packedWord(19,46,288249982372421243,0x7601b441ec82694d10e67bcca3a651377a430dc1c9548968ef05b751b75686c672cc2049ef3f8749824c7637327c595dfaa2ea916577ea8baa46a1fda82cb12aec489e192cf88f33c60714672786e80dd1d05e5dc85b1710645aba2073c1b373f421d82d2d7059000000000000),true⟩⟩⟩
theorem q94xContractValid : q94xContract.Valid 19 := ⟨⟨q94xRead2Ok,q94xRead4Ok⟩,⟨q94xRead5Ok,q94xRead6Ok⟩,⟨q94xRead8Ok,q94xRead9Ok⟩,⟨q94xRead11Ok,q94xRead8Ok⟩,⟨⟨q94xRead13Ok,⟨q94xRead15Ok,q94xRead16Ok⟩⟩,⟨q94xRead13Ok,⟨q94xRead15Ok,q94xRead16Ok⟩⟩⟩,⟨q94xRead18Ok,q94xRead19Ok⟩,⟨q94xRead21Ok,q94xRead22Ok⟩⟩
theorem q94xCheck : Quick.ContractData.empty q94xContract 19 .long q94xInput = true := by decide +kernel
theorem q94xDone  : Solved pMiddleZero .long 1 19 q94xInput := Quick.empty q94xContractValid q94xCheck
end FreeOrder.FullInfo.Packed.GenZeroLong
