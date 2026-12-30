/* ビルドが書く、固定の名前のヘッダの見本。パッケージが一つのアダプタのため（flows = ["dsp.voice"] で一つに絞った形） */
#pragma once
#include "vc_syn.h"
#define ONSA_FLOW_COUNT 1
#define ONSA_FLOWS(X) X(vc_voice, VC_VOICE)
